/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Companion.ApproximationInputs
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace BlockCompanion
open BlockComplexity Polynomial Finset

/-- The explicit cutoff from the paper for digit runs, using the natural
logarithm of the base to bound the contribution of its prime factors. -/
def runThreshold (f : ℤ[X]) (b ν : ℕ) : ℕ :=
  ⌈((f.natDegree:ℝ)*(ridoutConstant f.natDegree ν)*(1+Real.log (weight f)+Real.log b) +
     Real.log (f.natDegree*(2*(weight f:ℝ))^f.natDegree))/Real.log b⌉₊

theorem runs_excluded (input : AnnouncedRidout) (f : ℤ[X])
    (irr : Irreducible (f.map (Int.castRingHom ℚ))) (deg : 2≤f.natDegree)
    (x : ℝ) (root : f.aeval x=0) (b : ℕ) [NeZero b] (hb : 1<b)
    (r lenRun ν : ℕ) (large : runThreshold f b ν ≤ r)
    (len : r+1≤(lenRun-2)*(ν+1)) :
    ∃ k<lenRun, digits x b (r+k)≠digits x b r := by
  by_contra! equal
  have two : 2 ≤ lenRun := by
    by_contra! z
    have zero : lenRun-2=0 := Nat.sub_eq_zero_of_le z.le
    rw [zero,zero_mul] at len
    omega
  let t := lenRun-1
  have length : r+1+ν+1≤t*(ν+1) := by
    have d : t=(lenRun-2)+1 := by dsimp [t]; omega
    rw [d,add_mul,one_mul]; omega
  have run := ridout_run input f irr deg x root b hb r t ν length (fun k hk => equal k (by dsimp [t] at hk; omega))
  let F := (f.natDegree:ℝ)*ridoutConstant f.natDegree ν
  have fp : 0≤F := by dsimp [F]; positivity
  have lp : 0<Real.log b := Real.log_pos (by exact_mod_cast hb)
  have primeBound : ∑ l ∈ b.primeFactors, Real.log l ≤ Real.log b := by
    rw [← Real.log_prod (s := b.primeFactors) (f := fun n : ℕ => (n:ℝ)) (fun p hp => (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero : (p:ℝ)≠0))]
    apply Real.log_le_log
    · exact prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
    · rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd (by omega : 0<b) (Nat.prod_primeFactors_dvd b)
  have cut := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr large)
  have bound := (div_le_iff₀ lp).mp cut
  change F*_+_ ≤ (r:ℝ)*Real.log b at bound
  change ((r+1+t:ℕ):ℝ)*Real.log b ≤ F*_+_ at run
  push_cast at run
  nlinarith [mul_le_mul_of_nonneg_left primeBound fp,mul_nonneg (Nat.cast_nonneg t) lp.le]
end BlockCompanion
