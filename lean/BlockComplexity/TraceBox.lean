/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic
/-! # Simultaneous denominator clearing at projective Weil height -/
@[expose] public section
noncomputable section
namespace BlockComplexity
open NumberField Height Module Finset Ideal
universe u v
variable {K : Type u} [Field K] [NumberField K] {ι : Type v} [Fintype ι]

/-- One rational integer clears every coordinate of a tuple with a unit
coordinate. All conjugates of all the resulting integers are bounded by the
relative projective multiplicative height of the original tuple. -/
theorem common_height_box (y : ι → K) (j : ι) (unit : y j=1) :
    ∃ m : ℕ, 0<m ∧ ∃ a : ι → 𝓞 K,
      (∀ i, (a i:K)=(m:K)*y i) ∧ ∀ i (w : InfinitePlace K), w (a i:K) ≤ mulHeight y := by
  classical
  choose d hd _ int using fun i => NumberField.exists_nat_le_mulHeight₁ (y i)
  let n := ∏ i, d i
  have np : 0<n := prod_pos fun i _ => (hd i).bot_lt
  have dmul (i) : IsIntegral ℤ ((n:K)*y i) := by
    obtain ⟨k,hk⟩ := dvd_prod_of_mem d (mem_univ i)
    change IsIntegral ℤ ((((∏ i, d i):ℕ):K) * y i)
    rw [hk,Nat.cast_mul,mul_right_comm]
    exact (int i).mul (isIntegral_natCast _)
  let a (i) : 𝓞 K := ⟨(n:K)*y i,dmul i⟩
  have pivot : a j=(n:𝓞 K) := by ext; change (n:K)*y j=n; rw [unit,mul_one]
  let I := Ideal.span (Set.range a)
  let J := Ideal.span ({(n:𝓞 K)} : Set _)
  have lower : J ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr (pivot ▸ Ideal.subset_span ⟨j,rfl⟩)
  have jnz : J≠⊥ := by simp [J,np.ne']
  let m := J.toAddSubgroup.relIndex I.toAddSubgroup
  have hm : m≠0 := (Ideal.isFiniteRelIndex jnz I).relIndex_ne_zero
  have clear (i) : (m:𝓞 K)*a i ∈ J := by
    rw [← nsmul_eq_mul]
    exact AddSubgroup.nsmul_relIndex_mem J.toAddSubgroup (show a i ∈ I.toAddSubgroup from Ideal.subset_span (s := Set.range a) ⟨i,rfl⟩)
  choose v hv using fun i => (Ideal.mem_span_singleton.mp (clear i))
  have eq (i) : (v i:K)=(m:K)*y i := by
    have h := congrArg (fun t : 𝓞 K => (t:K)) (hv i)
    change (m:K)*((n:K)*y i)=n*(v i:K) at h
    apply mul_left_cancel₀ (by exact_mod_cast np.ne' : (n:K)≠0)
    linear_combination -h
  refine ⟨m,hm.bot_lt,v,eq,?_⟩
  let e := finrank ℚ K
  have rank : m*I.absNorm=n^e := by
    dsimp only [e]; rw [← RingOfIntegers.rank,← Ideal.absNorm_span_natCast,Ideal.absNorm_eq_index,Ideal.absNorm_eq_index]
    exact AddSubgroup.relIndex_mul_index (Submodule.toAddSubgroup_mono lower)
  have rankR : (m:ℝ)*I.absNorm=(n:ℝ)^e := by exact_mod_cast rank
  let V (w : InfinitePlace K) := ⨆ i, w (a i:K)
  let F := ∏ᶠ (w : FinitePlace K), ⨆ i, w (a i:K)
  have nonzero : a≠0 := by intro h; have h' := congrFun h j; rw [pivot] at h'; change (n:𝓞 K)=0 at h'; exact np.ne' (by exact_mod_cast h')
  have finitePart : (I.absNorm:ℝ)*F=1 := absNorm_mul_finprod_finitePlace_eq_one nonzero
  have orig : mulHeight y=(∏ w, V w^w.mult)*F := by
    have h : (fun i => (a i:K))=(n:K) • y := rfl
    rw [← mulHeight_smul_eq_mulHeight y (by exact_mod_cast np.ne' : (n:K)≠0),← h,NumberField.mulHeight_eq]
    intro zero; exact nonzero (funext fun i => Subtype.ext (congrFun zero i))
  have rn : 0 < (n:ℝ) := by exact_mod_cast np
  have nle (w : InfinitePlace K) : (n:ℝ) ≤ V w := Finite.le_ciSup_of_le j (by rw [pivot]; simp)
  have nv : (n:ℝ)^e * F=m := by rw [← rankR,mul_assoc,finitePart,mul_one]
  intro i w
  have split : (n:ℝ)^(e-1)=(∏ u ∈ univ.erase w,(n:ℝ)^u.mult)*(n:ℝ)^(w.mult-1) := by
    apply mul_right_cancel₀ (b := (n:ℝ)) rn.ne'
    rw [pow_sub_one_mul (finrank_pos (R := ℚ) (M := K)).ne',mul_assoc,pow_sub_one_mul w.mult_ne_zero,prod_erase_mul _ _ (mem_univ _)]
    change (n:ℝ)^(finrank ℚ K)=_
    rw [← NumberField.totalWeight_eq_finrank,totalWeight_eq_sum_mult,← prod_pow_eq_pow_sum]
  have prodBound : (n:ℝ)^(e-1)*w (a i:K) ≤ ∏ u, V u ^ u.mult := calc
    _ = (∏ u ∈ univ.erase w,(n:ℝ)^u.mult)*((n:ℝ)^(w.mult-1)*w (a i:K)) := by rw [split,mul_assoc]
    _ ≤ (∏ u ∈ univ.erase w,V u^u.mult)*(V w^(w.mult-1)*V w) := by
      apply mul_le_mul
      · exact prod_le_prod₀ (fun _ _ => by positivity) (fun u _ => pow_le_pow_left₀ rn.le (nle u) _)
      · exact mul_le_mul (pow_le_pow_left₀ rn.le (nle _) _) (Finite.le_ciSup_of_le i (le_refl (w (a i:K)))) (apply_nonneg _ _) (pow_nonneg (rn.le.trans (nle w)) _)
      · positivity
      · exact prod_nonneg fun u _ => pow_nonneg (rn.le.trans (nle u)) _
    _ = _ := by rw [pow_sub_one_mul w.mult_ne_zero,prod_erase_mul _ _ (mem_univ _)]
  have wp : w (a i:K)=(n:ℝ)*w (y i) := by change w ((n:K)*y i)=_; simp
  rw [wp,← mul_assoc,pow_sub_one_mul (finrank_pos (R := ℚ) (M := K)).ne'] at prodBound
  have nonneg : 0 ≤ F := finprod_nonneg fun _ => Real.iSup_nonneg_of_nonnegHomClass ..
  calc
    w (v i:K) = (m:ℝ)*w (y i) := by rw [eq,map_mul]; simp
    _ = ((n:ℝ)^e*w (y i))*F := by rw [← nv]; ring
    _ ≤ _ := orig ▸ mul_le_mul_of_nonneg_right prodBound nonneg

end BlockComplexity
