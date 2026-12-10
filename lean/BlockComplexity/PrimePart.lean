/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace BlockComplexity
open Finset

theorem smooth_product {b m : ℕ} (hm : 0<m) (hb : b≠0)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ b) :
    ∏ p ∈ b.primeFactors, padicNorm p (m:ℚ) = (m:ℚ)⁻¹ := by
  have sub : m.primeFactors ⊆ b.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,smooth p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),hb⟩
  have e : ∏ p ∈ b.primeFactors, p^m.factorization p = m := by
    rw [← prod_subset sub (fun p _ h => by simp [Finsupp.notMem_support_iff.mp (show p ∉ m.factorization.support from h)])]
    exact Nat.prod_factorization_pow_eq_self hm.ne'
  calc
    _ = ∏ p ∈ b.primeFactors, ((p:ℚ)^m.factorization p)⁻¹ := by
      apply prod_congr rfl; intro p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      letI : Fact p.Prime := ⟨prime⟩
      simp [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hm.ne' : (m:ℚ)≠0),padicValRat.of_nat,Nat.factorization_def m prime]
    _ = _ := by rw [prod_inv_distrib]; exact congrArg Inv.inv (by exact_mod_cast e)

/-- Cancellation from the displayed periodic denominator can only decrease
its part supported outside the primes of the base. -/
theorem denominator_saving {b q r s : ℕ} (hb : 1<b) (hs : 0<s) (hq : 0<q)
    (divides : q ∣ b^r*(b^s-1)) :
    (q:ℚ)*(∏ p ∈ b.primeFactors, padicNorm p (q:ℚ)) ≤ (b^s-1:ℕ) := by
  obtain ⟨u,v,hu,hv,eq⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  subst q
  have up : 0<u := Nat.pos_of_ne_zero (left_ne_zero_of_mul hq.ne')
  have vp : 0<v := Nat.pos_of_ne_zero (right_ne_zero_of_mul hq.ne')
  have sm := smooth_product up (by omega : b≠0) (fun p hp h => hp.dvd_of_dvd_pow (h.trans hu))
  have pm : (∏ p ∈ b.primeFactors, padicNorm p ((u*v:ℕ):ℚ)) =
      (∏ p ∈ b.primeFactors,padicNorm p (u:ℚ))*(∏ p ∈ b.primeFactors,padicNorm p (v:ℚ)) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl; intro p hp
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [Nat.cast_mul,padicNorm.mul]
  have small : (∏ p ∈ b.primeFactors, padicNorm p (v:ℚ)) ≤ 1 := by
    have le := prod_le_prod₀ (s := b.primeFactors) (f := fun p => padicNorm p (v:ℚ)) (g := fun _ => (1:ℚ)) (fun p _ => padicNorm.nonneg _) (fun p hp => by letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩; exact padicNorm.of_nat v)
    simpa using le
  rw [pm,sm,Nat.cast_mul]
  calc
    _ = (v:ℚ)*(∏ p ∈ b.primeFactors, padicNorm p (v:ℚ)) := by field_simp [up.ne']
    _ ≤ v := mul_le_of_le_one_right (by positivity) small
    _ ≤ _ := by exact_mod_cast Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hs.ne' hb)) hv

end BlockComplexity
