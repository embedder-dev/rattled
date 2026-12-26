module

public import Chip.Theory.Theorems

/-! `ProfileMonotone` and `UnionCovers`, rule by rule. -/

@[expose] public section
namespace Chip

theorem profileMonotone : Theorems.ProfileMonotone := by
  intro C E P R S cfg q le s l t h
  cases h with
  | start a => exact .start a
  | commit a => exact .commit a
  | any a b => exact .any a b
  | choice a b => exact .choice a (le _ _ b)
  | load a b c => exact .load a b (c.mono le)
  | store a b c => exact .store a b (c.mono le)
  | storeLate a b c => exact .storeLate a b (le _ _ c)
  | dmb a => exact .dmb a
  | dsb a b => exact .dsb a b
  | land a b => exact .land a (b.mono le)
  | unfence a => exact .unfence a
  | platform a => exact .platform (a.mono le)
  | input a => exact .input (a.mono le)

theorem unionCovers : Theorems.UnionCovers := by
  intro C E P R S cfg revisions s inv h p m
  have le := profileMonotone C E P R S { cfg with profile := p } (Profile.unionAll revisions)
    (Profile.le_unionAll m)
  exact Lts.Always.mono le h

end Chip
