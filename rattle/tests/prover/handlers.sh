#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks what the verdict on a chip's program covers of its interrupt handlers. With plain ones it is about the
# program that they interrupt. With any other it is about `main` alone, and says so. Then checks how the program's
# own theorem about a chip joins it.
source "$(dirname "$0")/steps.sh"
library=app
logic+=(--untracked --target thumbv8m.main-none)

main='#[partial] fn main() {}'
# Takes the program's handlers, and gives its verdict.
verdict() {
  echo "#![targets(\"thumbv8m.main-none\")] $1 $main" > "$work/main.rt"
  step theorem app "${logic[@]}" "$work/main.rt"
  step verdict app "${logic[@]}" --mir "$work/app.theorem"
}

covers_all() {
  verdict "$1" 2> "$work/notes" || { cat "$work/notes"; exit 1; }
  if grep "with no interrupts" "$work/notes"; then
    echo "expected a verdict about the handlers of: $1"
    exit 1
  fi
}

# Takes the program's handlers, and then the paths of those that the verdict leaves out.
leaves_out() {
  verdict "$1" 2> "$work/notes" || { cat "$work/notes"; exit 1; }
  grep "with no interrupts" "$work/notes" | cut -d '`' -f 2 | sort > "$work/named"
  printf '%s\n' "${@:2}" | diff - "$work/named"
}

plain='#[interrupt(line = 5)] #[total] fn tick() {}'
covers_all ""
covers_all "$plain"
# A handler's contract is found wherever it is, though nothing can call it.
covers_all "$plain mod driver { pub mod timer { #[interrupt(line = 0)] #[total] fn tick() {} } }"
covers_all "#[interrupt(line = 479)] #[total] pub fn tick() ensures { ⊤ } {}"
# One that accesses registers may ask only for those that it lists, which its contract does for it.
listed='#[interrupt(line = 42, registers = [(0x4001_2C10, 4)])] #[total] fn on_timer()'
covers_all "$plain $listed {}"

leaves_out "#[interrupt(line = 5)] #[partial] fn tick() {}" app::tick
leaves_out "$plain #[interrupt(line = 6)] #[total] fn tock() requires { ⊤ } {}" app::tock
leaves_out "$listed requires { ⊤ } {}" app::on_timer
leaves_out "mod driver { #[interrupt(line = 1)] #[partial] fn a() {} #[interrupt(line = 2)] #[partial] fn b() {} }" \
  app::driver::a app::driver::b

# Nothing proves yet that a `main` that handlers interrupt ends.
main='#[total] fn main() {}'
covers_all ""
leaves_out "$plain" main
main='#[partial] fn main() {}'

if ! fails verdict "$plain mod other { #[interrupt(line = 5)] #[total] fn tick() {} }" ||
  ! grep -q "both handlers of interrupt line 5" "$work/errors"; then
  echo "expected two handlers of one line to be refused"
  cat "$work/errors"
  exit 1
fi

# ---- The program's own theorem about a chip

# Takes the program's handlers, the type of the theorem that `on_the_chip` starts from, up to the claim, and that of
# `Statement`, which has its own `limits crates main handlers`. The two may differ only in the names.
joins() {
  cat > "$work/Lib.antt" << 'END'
from RattleGenerated.Prelude use ThisTarget
mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where
pub mod Board
END
  cat > "$work/Board.antt" << END
from RattleGenerated.Prelude use ThisTarget
mod Board {𝓁} ⦃this_target : ThisTarget⦄ where
use Rattle.app.contracts {𝓁} as contracts
from Prim.Native.Nat use ℕ
from RattleBaremetal.Verified use IsVerifiedOnEveryChip
from RattleGuarantees.Crates use CrateCode
from RattleInterrupts.EveryCore use IsVerifiedOnEveryCore
from RattleLanguage.Limits use CompilationConfig
from RattleStatements.Linking.ChipClaim use chip_claim
from std.List use List, [], ◌∷◌

abbrev pub Statement : CompilationConfig → List CrateCode → ℕ → List (ℕ × ℕ) → Type _
Statement limits crates main handlers = $3 (chip_claim contracts.main-claim)

pub on_the_chip : {limits : CompilationConfig} {crates : List CrateCode} {main : ℕ}
    → $2 (chip_claim contracts.main-claim)
    → $2 (chip_claim contracts.main-claim)
on_the_chip verified = verified
END
  echo "#![targets(\"thumbv8m.main-none\")] $1 $main" > "$work/main.rt"
  rm -f "$work/app.verdict"
  step theorem app "${logic[@]}" --antt "Lib.antt=$work/Lib.antt" --antt "Board.antt=$work/Board.antt" --chip-theorem Board "$work/main.rt"
  step verdict app "${logic[@]}" --mir --chip-theorem "${4:-Board}" "$work/app.theorem"
}

refuses() {
  if ! fails joins "${@:2}" || ! grep -q -- "$1" "$work/errors"; then
    echo "expected this chip theorem to be refused, with \`$1\`: ${*:2}"
    cat "$work/errors"
    exit 1
  fi
  [ ! -e "$work/app.verdict" ] || { echo "a refused verdict wrote its MIR"; exit 1; }
}

chip='IsVerifiedOnEveryChip limits crates main'
core='IsVerifiedOnEveryCore limits crates main'
wake='[ (5, contracts.tick-contract.id) ]'
joins "" "$chip" "$chip"
joins "$plain" "$core $wake" "$core handlers"
# These start from the theorem about the program without its handler, or say something about another table.
refuses "here .* of .on_the_chip" "$plain" "$chip" "$chip"
refuses Board.Statement "$plain" "$core $wake" "$core []"
refuses Panel "" "$chip" "$chip" Panel
refuses "with all of its handlers" "#[interrupt(line = 5)] #[partial] fn tick() {}" "$chip" "$chip"
