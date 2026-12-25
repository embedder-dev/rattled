# Sources

What the chip models are built from, with the versions read. A change of version is a change to the model: re-read the affected parts and update this file in the same pull request.

## STM32H563 (NUCLEO-H563ZI)

| Source | Version | Where | Used for |
|---|---|---|---|
| ES0565, STM32H562xx/563xx/573xx device errata | Rev 9, November 2026 | st.com, read 20 Dec 2026 | Revision profiles and errata overlays ([survey](../chips/stm32h5/errata/survey.md)) |
| RM0481, STM32H52x/H53x/H56x/H57x reference manual | Rev 5 (PDF sha256 0001ab2a6ed8d31553cf6bbdf732fde16545ab5b3a7147fc8835432c3707657a), read as Markdown converted from the PDF. Rev 6 (20 Nov 2026) changes 3.8.2, 7.11.17, Table 51, 18.4.3, 66.12.4 and Table 868; none of those is modelled yet | st.com | Peripheral behaviour, reset values, clock tree, flash wait states |
| DS14258, STM32H562/H563 datasheet | Rev 6 (PDF sha256 f9497fcad236b767810db349d3b8e54829c29cf81a3e4c46ea31ade437871144) | st.com | Memory sizes and operating limits of the part |
| UM3115, STM32H5 Nucleo-144 user manual | Rev 3 (PDF sha256 f9e04bfe32b5dde17b06b043552bb37fef52591c4f6753dc3833193a724cdec9) | st.com | The board: HSE from ST-LINK's 8 MHz MCO, the VCP on USART3 |
| PM0264, STM32 Cortex-M33 programming manual | Rev 8 (PDF sha256 6e42f26331c28aab3ef88d4a271c9e596b10090a594ebc2011edd1a265e50903) | st.com | Core peripherals as ST configures them (NVIC priority bits, SysTick) |
| STM32H563.svd (CMSIS-SVD, ST, Apache-2.0) | file version 1.8; SHA-256 `d2c3ce6b7a516ea882573a3f244cc26c167c3445119ae136ed8414777830766e` | `modm-io/cmsis-svd-stm32` at `e79021accd49bf19bd0b16065f5471fb073ff3ac`, `stm32h5/STM32H563.svd` (an unmodified copy of ST's file) | Register skeletons: addresses, fields, reset values, access ([`tools/svd2model`](../tools/svd2model)) |
| STM32CubeH5 CMSIS device header `stm32h563xx.h` (ST, Apache-2.0) | SHA-256 `563aeb7a90e100821f740efedc564ff0a5d992469c43b8ed3f2b612b8878626b` | `STMicroelectronics/cmsis-device-h5` at `884b8dc78e41cbfca008363342b17f4a9e8641f7` | Cross-check of the SVD (interrupt numbers, bases) |

The board: NUCLEO-H563ZI, silicon revision X (DBGMCU_IDCODE = 0x10076484, so DEV_ID 0x484 and REV_ID 0x1007), read on 20 Dec 2026 with OpenOCD through AP0. ES0565 Table 2 maps REV_ID to revisions: A 0x1000, Z 0x1001, X 0x1007, W 0x100F.

## Armv8-M (Cortex-M33)

| Source | Version | Where | Used for |
|---|---|---|---|
| DDI0553, Armv8-M Architecture Reference Manual | A.k (2019) | documentation-service.arm.com | The core profile, through [`tools/armspec`](../tools/armspec/README.md) |
| Arm Cortex-M33 Processor Technical Reference Manual and datasheet | to be recorded | developer.arm.com | IMPLEMENTATION DEFINED choices of the M33 |

## Licences

- ST's SVD files and CMSIS headers are Apache-2.0. We fetch the SVD at a pinned commit and check its hash rather than commit the 15 MB file; the generated chip map names its source.
- Arm's manual may not be reproduced without Arm's permission. The PDF and the Lean that `armspec` generates from it stay out of the repository (`chip-model/ci.sh` fails if either is tracked), and each developer generates them locally.
- ST's reference manual and errata sheet are ST's copyright. The model and its docs cite section numbers and paraphrase; they do not copy text.
