# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computations for the even-order deeply critical cliques. | Sections 1, 4, 5, 8 | 3 s |
| `paper/figures/make_hero.py` | Wide page-one graphic, drawn at print scale (6.51 in x 1.60 in). | not named in the text | 20 s |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

## Files that the paper promises

"Two archived literature logs (evidence/litsearch.md and evidence/family-search/searchlog.md) found no prior"

- `evidence/litsearch.md`: a copy; the use of our search accounts and the names of our working sessions are taken out; the record files that it names are not here. SHA-256 of the original: `e3e4cba0a5e4b7243c073d5ddfe527e666cc04db98cb51f9e782865e7c420c98`; of this copy: `be46f7c0ee8516114fdcbaf2c0dee5322096ee10d3b18e3078da6fdea1b11ba1`.
- `evidence/family-search/searchlog.md`: a copy; the use of our search accounts and the names of our working sessions are taken out; the record files that it names are not here. SHA-256 of the original: `661ec16fea381cea2b22fa319e655ed9d8b9e028bea1ba68fdc16fe994754cdd`; of this copy: `54713c1f5cfcda6aa07590dfcdb9e9a9408bfa99718b6697e61e194ba977c00c`.

These files belong to the edition 2026-12-16-v4 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `a56b5f57cad3de3a6d8457fc438496dd45da353acdebb4e33d20fe6c910cae96`; of this copy: `f1f5fa3fc3ff7b36ab9248430b049e674ca3586b6e867c970b82235337270f23`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `f3c1a6282af2a226797f786b9479ff6600718bf8cc865aedd7940f5b9f300aac`; of this copy: `b72cf8d145792f4a19c25d7a336881c9820a9de6c424d9386aeb1303706f0ab0`.
