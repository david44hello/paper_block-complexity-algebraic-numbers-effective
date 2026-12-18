/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import BlockComplexity.Certificates
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
/-! # UNREFEREED effective Ridout and Roth statements, supplied as propositions -/
@[expose] public section
noncomputable section
namespace BlockCompanion
open BlockComplexity Polynomial Finset

def ridoutConstant (d ν : ℕ) : ℕ :=
  let e := (2*d+4)^(24*(ν+1)^2+2)
  2^(((d+ν+2)^e+2)^16000)

def rothConstant (d ν : ℕ) : ℕ :=
  2^(2^64*(ν+1)^6*(Nat.log 2 (d*(ν+1))+2)^5)

def localWeight (S : Finset ℕ) (p : ℤ) (q : ℕ) : ℝ :=
  (∏ l ∈ S, (padicNorm l (p:ℚ)*padicNorm l (q:ℚ)):ℚ)

def AnnouncedRidout : Prop := ∀ (f : ℤ[X]) (ν : ℕ), 2≤f.natDegree →
  Irreducible (f.map (Int.castRingHom ℚ)) → ∀ x : ℝ, f.aeval x=0 →
  ∀ (S : Finset ℕ), (∀ l∈S, l.Prime) → ∀ (p : ℤ) (q : ℕ), p≠0 → 0<q → IsCoprime p (q:ℤ) →
  ridoutConstant f.natDegree ν*(1+Real.log (weight f)+∑ l ∈ S, Real.log l) ≤ Real.log q →
  (q:ℝ)^(-2-1/((ν:ℝ)+1)) < |x-(p:ℝ)/q| * localWeight S p q

def AnnouncedRoth : Prop := ∀ (f : ℤ[X]) (ν : ℕ), 2≤f.natDegree →
  Irreducible (f.map (Int.castRingHom ℚ)) → ∀ x : ℝ, f.aeval x=0 →
  ∀ (p : ℤ) (q : ℕ), 0<q → rothConstant f.natDegree ν*(1+Real.log (weight f)) ≤ Real.log q →
  (q:ℝ)^(-2-1/((ν:ℝ)+1)) < |x-(p:ℝ)/q|

private theorem weight_bound (b : ℕ) (p : ℤ) (q : ℕ) :
    localWeight b.primeFactors p q ≤ ((∏ l ∈ b.primeFactors,padicNorm l (q:ℚ)):ℚ) := by
  unfold localWeight
  exact_mod_cast (prod_le_prod₀ (s := b.primeFactors)
    (f := fun l => padicNorm l (p:ℚ)*padicNorm l (q:ℚ)) (g := fun l => padicNorm l (q:ℚ))
    (fun l _ => mul_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _)) (fun l hl => by
      letI : Fact l.Prime := ⟨Nat.prime_of_mem_primeFactors hl⟩
      exact mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int p)))

/-- Effective exclusion of long runs of identical digits from the Ridout
input alone. A run of length t+1 begins immediately after the first r digits.
The length condition uses integers and the logarithmic bound is explicit. -/
theorem ridout_run (input : AnnouncedRidout) (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (d : 2≤f.natDegree) (x : ℝ) (root : f.aeval x=0) (b : ℕ) [NeZero b] (hb : 1<b)
    (r t ν : ℕ) (len : r+1+ν+1 ≤ t*(ν+1))
    (run : ∀ k≤t, digits x b (r+k)=digits x b r) :
    ((r+1+t:ℕ):ℝ)*Real.log b ≤
      f.natDegree*(ridoutConstant f.natDegree ν)*(1+Real.log (weight f)+∑ l ∈ b.primeFactors,Real.log l) +
      Real.log (f.natDegree*(2*(weight f:ℝ))^f.natDegree) := by
  classical
  have st : Stammers (digits x b) r 1 t := ⟨Nat.one_pos,fun k hk => by simpa only [Nat.mod_one,Nat.add_zero] using run k (by omega)⟩
  obtain ⟨p,q,hq,cp,hd,hqb,err,liou⟩ := stammer_length_bound f irr d x root b hb st
  let A : ℝ := f.natDegree*(2*(weight f:ℝ))^f.natDegree
  let L : ℝ := ridoutConstant f.natDegree ν*(1+Real.log (weight f)+∑ l ∈ b.primeFactors,Real.log l)
  have br : 1<(b:ℝ) := by exact_mod_cast hb
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have wp : 1 ≤ weight f := (root_bound (by intro e; simp [e] at d) root).1
  have lpos : 0≤L := by
    have hlog : 0 ≤ Real.log (weight f) := Real.log_nonneg (by exact_mod_cast wp)
    have primeLog : 0 ≤ ∑ l ∈ b.primeFactors,Real.log l := sum_nonneg fun l hl => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_le)
    dsimp [L]; positivity
  have logq : Real.log q ≤ L := by
    by_cases z : p=0
    · rw [z,isCoprime_zero_left] at cp
      have one : q=1 := by simpa [Int.isUnit_iff] using cp
      simpa [one] using lpos
    by_contra! big
    have strict := input f ν d irr x root _ (fun _ hl => Nat.prime_of_mem_primeFactors hl) p q z hq cp big.le
    have sav := denominator_saving (r := r) (s := 1) hb Nat.one_pos hq hd
    have weight : localWeight b.primeFactors p q ≤ (b:ℝ)/q := by
      apply (le_div_iff₀ qp).mpr
      have e : (q:ℝ)*(↑(∏ l ∈ b.primeFactors,padicNorm l (q:ℚ)):ℝ) ≤ b := by
        exact_mod_cast sav.trans (show ((b^1-1:ℕ):ℚ)≤b by exact_mod_cast (by simp : b^1-1≤b))
      rw [mul_comm] at e
      exact (mul_le_mul_of_nonneg_right (weight_bound b p q) qp.le).trans e
    let ε : ℝ := 1/((ν:ℝ)+1)
    have lenR : ((r:ℝ)+1)*(1+ε) ≤ (r:ℝ)+t := by
      dsimp [ε]; field_simp; nlinarith [show ((r:ℝ)+1+ν+1) ≤ (t:ℝ)*(ν+1) by exact_mod_cast len]
    have power : (q:ℝ)^(1+ε) ≤ (b:ℝ)^(r+t) := calc
      _ ≤ ((b:ℝ)^(r+1))^(1+ε) := Real.rpow_le_rpow qp.le (by exact_mod_cast hqb.le) (by dsimp [ε]; positivity)
      _ = (b:ℝ)^(((r:ℝ)+1)*(1+ε)) := by rw [← Real.rpow_natCast (b:ℝ) (r+1),← Real.rpow_mul (zero_le_one.trans br.le)]; push_cast; rfl
      _ ≤ _ := by rw [← Real.rpow_natCast (b:ℝ) (r+t),Nat.cast_add]; exact Real.rpow_le_rpow_of_exponent_le br.le lenR
    have ln : 0≤localWeight b.primeFactors p q := by
      unfold localWeight
      exact_mod_cast (prod_nonneg (s := b.primeFactors) (fun l _ => mul_nonneg (padicNorm.nonneg (p := l) (p:ℚ)) (padicNorm.nonneg (p := l) (q:ℚ))))
    have small : |x-(p:ℝ)/q| * localWeight b.primeFactors p q ≤ (q:ℝ)^(-2-ε) := calc
      _ ≤ ((b:ℝ)^(r+1+t))⁻¹ * ((b:ℝ)/q) := mul_le_mul err weight ln (by positivity)
      _ = ((b:ℝ)^(r+t)*(q:ℝ))⁻¹ := by rw [show r+1+t=(r+t)+1 by omega,pow_succ]; field_simp
      _ ≤ ((q:ℝ)^(1+ε)*q)⁻¹ := by gcongr
      _ = _ := by rw [← Real.rpow_add_one qp.ne',← Real.rpow_neg qp.le]; congr 1; ring
    exact strict.not_ge small
  have logbound := Real.log_le_log (show 0<(b:ℝ)^(r+1+t) by positivity) liou
  have pos : 0<A := by dsimp [A]; positivity
  change _ ≤ Real.log (A*(q:ℝ)^f.natDegree) at logbound
  rw [Real.log_mul pos.ne' (pow_ne_zero _ qp.ne'),Real.log_pow,Real.log_pow] at logbound
  change _ ≤ _+Real.log A
  nlinarith [mul_le_mul_of_nonneg_left logq (Nat.cast_nonneg f.natDegree : (0:ℝ)≤f.natDegree)]

end BlockCompanion
