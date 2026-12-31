# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/certificate/charter_check.py` | Exact zero-float Q[i] Schur-Cohn verification of Sendov hand cases. | not named in the text | not run for this page; used by `certificate/m1_verify.py` |
| `paper/certificate/exact_qi.py` | Exact zero-float Q[i] polynomial and Schur-Cohn disk-root arithmetic. | not named in the text | not run for this page; used by `certificate/charter_check.py`, `certificate/m1_verify.py` |
| `paper/certificate/m1_certs.py` | Exact zero-float rational certificates and Q[i] witnesses for Sendov critical-gap bounds. | not named in the text | not run for this page; used by `certificate/m1_verify.py` |
| `paper/certificate/m1_verify.py` | Exact zero-float verifier for Sendov quantitative critical-gap certificates. | Sections 3, 6 | not run for this page |
| `paper/compute.py` | Exact certificate calculations and selected counts for the Sendov critical gap. | not named in the text | 15 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| If the Borcea 2-variance bound holds in degree n >= 2, then 1/n is admissible for degree n. | Lean proof assuming Borcea 2-variance bound (Bouthat-Fallat; Zhang) Pure-kernel Lean 4 proof; axioms limited to propext, Classical.choice and Quot.sound; Box 1 definitions only. The Borcea 2-variance theorem enters as an explicit hypothesis parameter, not an axiom. | none named |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output, with the records that are named below. They ended without an error and gave the recorded text files here again byte for byte.
These records are from earlier runs that were not repeated for this page: `certificate/m1_verify.out`.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

## Records that are not here as they were

A program below also reads records of how the paper was made. We do not publish them as they are. The program was run with them, ended without an error and gave its recorded output; with the files of this folder alone it stops where it reads them.

- `compute.py` reads `data/m1_receipt.json`, not in this folder
- `compute.py` reads `data/m1_aux_witnesses.json`, of which the copy here differs, see Checksums
- `compute.py` reads `data/m1_certs_4_20.json`, of which the copy here differs, see Checksums
- `compute.py` reads `data/quartic_verifier_receipt.json`, not in this folder
- `compute.py` reads `data/lean_receipt.json`, of which the copy here differs, see Checksums
- `compute.py` reads `certificate/m1_receipt.json`, not in this folder

## Copies with changes

Read by `compute.py`:

- `data/m1_certs_4_20.json`: a copy; the path to the original draft is replaced by the path to the identical source in this repository. SHA-256 of the original: `038c1b232b327a8d1f634cbce655548dea461d066d4a7381b50003aac1b33fd5`; of this copy: `2007ad75f6722515b414205342fd8440fc6369984655453c242f96c9b8a58de1`.
- `data/m1_aux_witnesses.json`: a copy; the path to the original draft is replaced by the path to the identical source in this repository. SHA-256 of the original: `4961b1c5f64ad091b532ec372d9b9deb9ec7a3dc9ccea8c37b434b317d7048be`; of this copy: `db95a53487ff285783a76b92b1a410e23a05262eea033c89dc685fded617cb31`.

These files belong to the edition 2026-12-31-v13 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v15 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `data/lean_receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `70bd9b2ed418d26b97c4a260df4d16c5b3291002fc90aed2b806a84fc6c55eb9`; of this copy: `cb4b89de813578893f7f87b62ff77a3b9776bcb7b0349853d9929abe1e77e6e7`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `487d7a747c0366a0f6757d05088135af297ee9de0e82ac4919cfdaceb3ef3a22`; of this copy: `440f06f3ddfa548bc61e94bcaf3082c605bec5fb7e92a405aa7aa8d304faf85e`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals; a witness that the Lean receipt of this package lists as checked is marked `verified`; the original has `pending_replay` there. SHA-256 of the original: `a4fe4119ffa3981912d065d0a22b2aea3c04a63c21fe45d5bc235fe0929cf548`; of this copy: `3b1baa0c9c26518161fd5bf6e07717499eff034ce4f97574c5c7d15e1ba27425`.
