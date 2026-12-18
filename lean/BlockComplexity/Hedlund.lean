/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import BlockComplexity.Words
import Mathlib.Tactic
/-! # Quantitative one-sided Morse–Hedlund dichotomy -/
@[expose] public section
namespace BlockComplexity
universe u
variable {A : Type u} [Finite A]

/-- p(n) ≤ n forces eventual periodicity with preperiod plus period at most p(n). -/
theorem morse_hedlund (w : ℕ → A) (n : ℕ) (low : complexity w n ≤ n) :
    ∃ r s, 0<s ∧ r+s ≤ complexity w n ∧ ∀ k, w (r+k)=w (r+k%s) := by
  classical
  let B (t i : ℕ) := fun j : Fin t => w (i+j)
  let T (t : ℕ) := Set.range (B t)
  let trunc (t : ℕ) (x : T (t+1)) : T t := ⟨fun j => x.val j.castSucc,by
    obtain ⟨k,hk⟩ := x.property
    exact ⟨k,funext fun j => congrFun hk j.castSucc⟩⟩
  have surj (t : ℕ) : Function.Surjective (trunc t) := by
    rintro ⟨_,k,rfl⟩; exact ⟨⟨B (t+1) k,⟨k,rfl⟩⟩,rfl⟩
  have mono : Monotone (complexity w) := monotone_nat_of_le_succ fun t =>
    Nat.card_le_card_of_surjective (trunc t) (surj t)
  have base : 1 ≤ complexity w 0 := by
    letI : Nonempty (T 0) := ⟨B 0 0,⟨0,rfl⟩⟩
    exact Nat.card_pos
  have plateau : ∃ k<n, complexity w (k+1)=complexity w k := by
    by_contra! h
    have grow (i : ℕ) (le : i≤n) : i+1≤complexity w i := by
      induction i with
      | zero => exact base
      | succ i ih =>
        have a := ih (by omega)
        have b := mono (Nat.le_succ i)
        have c := h i (by omega)
        change complexity w i ≤ complexity w (i+1) at b
        change i+1+1 ≤ complexity w (i+1)
        omega
    have := grow n le_rfl; omega
  obtain ⟨k,hk,eq⟩ := plateau
  letI : Fintype (T k) := Fintype.ofFinite _
  letI : Fintype (T (k+1)) := Fintype.ofFinite _
  have cards : Fintype.card (T (k+1))=Fintype.card (T k) := by
    simpa only [Nat.card_eq_fintype_card] using (show Nat.card (T (k+1))=Nat.card (T k) from eq)
  have inj : Function.Injective (trunc k) := (Fintype.bijective_iff_surjective_and_card _).mpr ⟨surj k,cards⟩ |>.1
  have extend {i j : ℕ} (e : B k i=B k j) : B (k+1) i=B (k+1) j := by
    have a : trunc k ⟨B (k+1) i,⟨i,rfl⟩⟩=trunc k ⟨B (k+1) j,⟨j,rfl⟩⟩ := Subtype.ext e
    exact congrArg Subtype.val (inj a)
  obtain ⟨r,s,bound,hs,word⟩ := complexity_stammer w k
  have initial : B k (r+s)=B k r := by
    funext j
    have e := word (s+j.val) (by omega)
    have h := word j.val (by omega)
    simpa only [B,Nat.add_mod_left,Nat.add_assoc] using e.trans (by simpa only [Nat.add_mod_left] using h.symm)
  have all (i : ℕ) : B k (r+s+i)=B k (r+i) := by
    induction i with
    | zero => simpa using initial
    | succ i ih =>
      funext j
      have e := congrFun (extend ih) j.succ
      simpa [B,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
  have repeatAll (i : ℕ) : w (r+s+i)=w (r+i) := by
    simpa [B] using congrFun (extend (all i)) (0 : Fin (k+1))
  exact ⟨r,s,hs,bound.trans (mono hk.le),fun i => (overlap_stammers w (t := i+1) hs (fun j _ => repeatAll j)).2 i (by omega)⟩

end BlockComplexity
