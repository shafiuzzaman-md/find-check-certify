# Patch certification, toy proofs

These two files state and check the example used in `../certify.html`. A function
reads a 200-entry table with an unchecked index, and five candidate patches all
stop the known crash input. The theorems say what each patch does on every input
in the domain (two bytes, 65,536 inputs).

| File | Proof assistant | Version used |
|---|---|---|
| `PatchCert.lean` | Lean 4 | 4.36.0 |
| `PatchCert.v` | Rocq | 9.0.1 (Docker image `rocq/rocq-prover:9.0`) |

Both files use only the standard library that ships with the tool.

## Re-check them

Lean, about three minutes on a laptop because the five count theorems are
evaluated inside the kernel.

    lean PatchCert.lean

Rocq, a few seconds.

    rocq compile PatchCert.v

or, without installing Rocq,

    docker run --rm -v "$PWD":/work -w /work rocq/rocq-prover:9.0 rocq compile PatchCert.v

A successful run prints no errors and then the axiom report below.

## What is checked

- `patchB_removes`. Under Patch B no input in the domain violates memory safety.
- `patchB_preserves`. On every input where the original was safe, Patch B returns what the original returned.
- `patchA_remaining`. Patch A leaves exactly the inputs with `num = 200` vulnerable.
- `patchA_not_complete`. The claim "Patch A removes every violation" is false.
- `patchA_counts` to `patchE_counts`. The number of inputs in each of the five classes (removed, remaining, introduced, divergent, equivalent) for each patch.

| Patch | removed | remaining | introduced | divergent | equivalent |
|---|---|---|---|---|---|
| A, off by one | 14080 | 256 | 0 | 0 | 51200 |
| B, exact bound | 14336 | 0 | 0 | 0 | 51200 |
| C, merged check | 14336 | 0 | 0 | 200 | 51000 |
| D, adds a cache | 14336 | 0 | 3200 | 0 | 48000 |
| E, reject all | 14336 | 0 | 0 | 51200 | 0 |

## Axiom reports, as printed

Lean (`#print axioms`), run on 2026-12-09.

    'PatchCert.patchB_removes' depends on axioms: [propext]
    'PatchCert.patchB_preserves' depends on axioms: [propext]
    'PatchCert.patchA_remaining' depends on axioms: [propext, Quot.sound]
    'PatchCert.patchA_not_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
    'PatchCert.patchA_counts' depends on axioms: [propext, Quot.sound]
    'PatchCert.patchB_counts' depends on axioms: [propext, Quot.sound]
    'PatchCert.patchC_counts' depends on axioms: [propext, Quot.sound]
    'PatchCert.patchD_counts' depends on axioms: [propext, Quot.sound]
    'PatchCert.patchE_counts' depends on axioms: [propext, Quot.sound]

These are Lean's three standard axioms. No `sorry` and no `native_decide` is used.

Rocq (`Print Assumptions`), same day, printed once for each of the nine theorems.

    Closed under the global context

The count theorems in Rocq are computed with `vm_compute`, so they also rely on
Rocq's bytecode evaluator in addition to the kernel's type checker.

## Limits

This is a toy. The model is written by hand in each proof assistant and is not
extracted from C code, and the proofs were written by hand, not emitted by an
analysis. Producing such certificates automatically for real patches is the
research project.
