/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.Data.Finite.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Counting blocks and extracting possibly overlapping repetitions -/

@[expose] public section
namespace BlockComplexity
universe u
variable {A : Type u}

/-- Distinct length-n factors occurring anywhere in the one-sided infinite word. -/
noncomputable def complexity (w : ℕ → A) (n : ℕ) := Nat.card (Set.range (fun i : ℕ => fun j : Fin n => w (i+j)))

/-- The word following the preperiod agrees with the periodic block up to s+t. -/
def Stammers (w : ℕ → A) (r s t : ℕ) : Prop :=
  0 < s ∧ ∀ k < s+t, w (r+k)=w (r+k%s)

theorem overlap_stammers (w : ℕ → A) {r s t : ℕ} (hs : 0<s)
    (repeatBlock : ∀ k<t, w (r+s+k)=w (r+k)) : Stammers w r s t := by
  refine ⟨hs,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases small : k<s
    · rw [Nat.mod_eq_of_lt small]
    · have sub : k-s<k := by omega
      calc
        w (r+k) = w (r+s+(k-s)) := by congr 1; omega
        _ = w (r+(k-s)) := repeatBlock _ (by omega)
        _ = w (r+(k-s)%s) := ih _ sub (by omega)
        _ = w (r+k%s) := by rw [← Nat.mod_eq_sub_mod (by omega : s≤k)]

/-- The repeated occurrences start no farther out than the actual complexity.
This also handles overlaps and words that are periodic from the start. -/
theorem complexity_stammer [Finite A] (w : ℕ → A) (n : ℕ) :
    ∃ r s : ℕ, r+s ≤ complexity w n ∧ Stammers w r s n := by
  classical
  let B (i : ℕ) := fun j : Fin n => w (i+j)
  let T := Set.range B
  let m := Nat.card T
  let f (i : Fin (m+1)) : T := ⟨B i,⟨i,rfl⟩⟩
  have notinj : ¬ Function.Injective f := by
    intro h
    have bound := Nat.card_le_card_of_injective f h
    rw [Nat.card_fin] at bound
    change m+1≤m at bound; omega
  obtain ⟨i,j,eq,ne⟩ : ∃ i j, f i=f j ∧ i≠j := by
    by_contra! h; exact notinj h
  wlog order : i<j generalizing i j
  · exact this j i eq.symm ne.symm (lt_of_le_of_ne (le_of_not_gt order) ne.symm)
  refine ⟨i.val,j.val-i.val,by change i.val+(j.val-i.val)≤m; omega,overlap_stammers w (by omega) ?_⟩
  intro k hk
  have e := congrFun (congrArg Subtype.val eq) (⟨k,hk⟩ : Fin n)
  change w (i.val+k)=w (j.val+k) at e
  simpa only [Nat.add_sub_of_le order.le] using e.symm

end BlockComplexity
