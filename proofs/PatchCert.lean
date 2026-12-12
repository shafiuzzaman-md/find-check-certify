/-!
# Patch certification, toy example

Machine-checked companion to the demo at `certify.html`.

The function `lookup` reads a 200-entry table using an index `num` taken from a
file and forgets to check it. Five candidate patches all stop the known crash
input. The theorems below state what each patch does on every input in the
domain, and the Lean kernel checks them.

Check with Lean 4 (no libraries needed):

    lean PatchCert.lean

This is a toy. The model is written by hand in Lean and is not extracted from
C code. Certifying real patches is the research project, not this file.
-/

namespace PatchCert

/-! ## The two programs and the contract -/

/-- What a call can do. The first two outcomes are memory-safety violations. -/
inductive Out where
  | readPastTable        -- xref[num] is out of bounds
  | writePastBuffer      -- seen[count] is out of bounds
  | errEmpty
  | errRange
  | value (n : Nat)
  deriving DecidableEq, Repr

def Out.violates : Out → Bool
  | .readPastTable | .writePastBuffer => true
  | _ => false

/-- The input domain: both inputs are bytes. -/
def D (num count : Nat) : Prop := num < 256 ∧ count < 256

/-- The vulnerable function. -/
def original (num count : Nat) : Out :=
  if num ≥ 200 then .readPastTable
  else if count = 0 then .errEmpty
  else .value (num * 16 + count)

/-- Patch A, off by one: `if (num > XREF_SIZE) return ERR_RANGE;` -/
def patchA (num count : Nat) : Out :=
  if num > 200 then .errRange else original num count

/-- Patch B, exact bound: `if (num >= XREF_SIZE) return ERR_RANGE;` -/
def patchB (num count : Nat) : Out :=
  if num ≥ 200 then .errRange else original num count

/-- Patch C, merged check: `if (num >= XREF_SIZE || count == 0) return ERR_RANGE;` -/
def patchC (num count : Nat) : Out :=
  if num ≥ 200 ∨ count = 0 then .errRange else original num count

/-- Patch D, adds a cache: the right check, then `seen[count] = 1;` with `seen[240]`. -/
def patchD (num count : Nat) : Out :=
  if num ≥ 200 then .errRange
  else if count ≥ 240 then .writePastBuffer
  else original num count

/-- Patch E, reject all: `return ERR_RANGE;` -/
def patchE (_num _count : Nat) : Out := .errRange

/-! ## Headline theorems -/

/-- Removal. Under Patch B no input in the domain violates memory safety. -/
theorem patchB_removes (num count : Nat) (_ : D num count) :
    (patchB num count).violates = false := by
  by_cases h : num ≥ 200 <;> by_cases h2 : count = 0 <;>
    simp [patchB, original, Out.violates, h, h2]

/-- Preservation. On every input where the original was safe, Patch B
    returns exactly what the original returned. -/
theorem patchB_preserves (num count : Nat) (_ : D num count)
    (safe : (original num count).violates = false) :
    patchB num count = original num count := by
  unfold patchB
  split
  · unfold original at safe; simp [*, Out.violates] at safe
  · rfl

/-- Patch A is incomplete, and the inputs it leaves vulnerable are exactly
    those with `num = 200`. -/
theorem patchA_remaining (num count : Nat) (_ : D num count) :
    (patchA num count).violates = true ↔ num = 200 := by
  unfold patchA original
  constructor
  · intro h
    split at h
    · simp [Out.violates] at h
    · split at h
      · omega
      · split at h <;> simp [Out.violates] at h
  · intro h; subst h; simp [Out.violates]

/-- The claim a faulty analysis would make about Patch A is false. -/
theorem patchA_not_complete :
    ¬ ∀ num count, D num count → (patchA num count).violates = false := by
  intro h
  have := h 200 0 (by unfold D; omega)
  simp [patchA, original, Out.violates] at this

/-! ## Certified counts -/

/-- The five classes PatchAnalyzer sorts inputs into. -/
inductive Class where
  | removed | remaining | introduced | divergent | equivalent
  deriving DecidableEq, Repr

def classify (p : Nat → Nat → Out) (num count : Nat) : Class :=
  let a := original num count
  let b := p num count
  if a.violates then (if b.violates then .remaining else .removed)
  else if b.violates then .introduced
  else if a = b then .equivalent else .divergent

/-- Counts of removed, remaining, introduced, divergent and equivalent inputs. -/
structure Tally where
  removed : Nat
  remaining : Nat
  introduced : Nat
  divergent : Nat
  equivalent : Nat
  deriving DecidableEq, Repr

def Tally.add (t : Tally) : Class → Tally
  | .removed => { t with removed := t.removed + 1 }
  | .remaining => { t with remaining := t.remaining + 1 }
  | .introduced => { t with introduced := t.introduced + 1 }
  | .divergent => { t with divergent := t.divergent + 1 }
  | .equivalent => { t with equivalent := t.equivalent + 1 }

/-- Sorts every input in the domain into its class and counts each class. -/
def tally (p : Nat → Nat → Out) : Tally :=
  Nat.fold 256 (fun num _ t =>
    Nat.fold 256 (fun count _ t => t.add (classify p num count)) t) ⟨0, 0, 0, 0, 0⟩

theorem patchA_counts : tally patchA = ⟨14080, 256, 0, 0, 51200⟩ := by decide +kernel
theorem patchB_counts : tally patchB = ⟨14336, 0, 0, 0, 51200⟩ := by decide +kernel
theorem patchC_counts : tally patchC = ⟨14336, 0, 0, 200, 51000⟩ := by decide +kernel
theorem patchD_counts : tally patchD = ⟨14336, 0, 3200, 0, 48000⟩ := by decide +kernel
theorem patchE_counts : tally patchE = ⟨14336, 0, 0, 51200, 0⟩ := by decide +kernel

end PatchCert

/-! ## Axioms each result depends on -/

#print axioms PatchCert.patchB_removes
#print axioms PatchCert.patchB_preserves
#print axioms PatchCert.patchA_remaining
#print axioms PatchCert.patchA_not_complete
#print axioms PatchCert.patchA_counts
#print axioms PatchCert.patchB_counts
#print axioms PatchCert.patchC_counts
#print axioms PatchCert.patchD_counts
#print axioms PatchCert.patchE_counts
