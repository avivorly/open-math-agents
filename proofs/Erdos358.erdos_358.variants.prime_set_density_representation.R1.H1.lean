import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1
import Mathlib.NumberTheory.Chebyshev

/-! Chebyshev's elementary estimate supplies the dyadic prime-index bound. -/

theorem OMA.PrimeIntervals.dyadic_prime_bound : OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1.H1 := by
  intro s
  let y := 16 * (s+1) * 2^s
  have ht : 1 ≤ (2:ℕ)^s := Nat.one_le_two_pow
  have ha : s+1 ≤ (2:ℕ)^s := s.lt_two_pow_self
  have hy : 1 < y := by dsimp [y]; nlinarith
  have hyp : y+1 ≤ 2^(2*s+5) := by
    calc
      y+1 ≤ 32*(2^s*2^s) := by
        have h := Nat.mul_le_mul_right (2^s) ha
        dsimp [y]; nlinarith
      _ = _ := by rw [show 2*s+5=s+s+5 by omega,pow_add,pow_add]; ring
  have hlog := Real.log_le_log (show 0 < (y:ℝ)+1 by positivity)
        (show (y:ℝ)+1 ≤ (2:ℝ)^(2*s+5) by exact_mod_cast hyp)
  rw [Real.log_pow] at hlog
  have hlogy := Real.log_le_log (show 0 < (y:ℝ) by exact_mod_cast Nat.zero_lt_of_lt hy)
    (show (y:ℝ) ≤ (y:ℝ)+1 by linarith)
  have hly : 0 < Real.log (y:ℝ) := Real.log_pos (by exact_mod_cast hy)
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcount : 2^s < Nat.primeCounting y := by
    by_contra! h
    have hc := (div_le_iff₀ hly).mp (Chebyshev.pi_ge y)
    have ha' : (Nat.primeCounting y : ℝ) ≤ (2:ℝ)^s := by exact_mod_cast h
    have hprod := mul_le_mul_of_nonneg_right ha' hly.le
    have hb := mul_le_mul_of_nonneg_left (hlogy.trans hlog) (show (0:ℝ) ≤ 2^s by positivity)
    have hn : (2*s+5) + 2^s*(2*s+5) < y := by dsimp [y]; nlinarith
    have hreal : ((2*s+5:ℕ):ℝ) + (2:ℝ)^s*((2*s+5:ℕ):ℝ) < y := by exact_mod_cast hn
    have hbad := mul_lt_mul_of_pos_right hreal htwo
    push_cast at hlog hb hbad
    nlinarith only [hlog,hc,hprod,hb,hbad]
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := y+1) hcount)

namespace OMA.PrimeIntervals

open Finset Filter Erdos358
open OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1

/-- Positive targets have only finitely many prime-interval representations. -/
theorem finite_representations {n : ℕ} (hn : 0 < n) :
    (intervalRepresentations (Nat.nth Nat.Prime) n).Finite := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨u,v⟩ ⟨_,_,hs⟩
  have huv : u ≤ v := by
    by_contra! h
    rw [Icc_eq_empty_of_lt h,Finset.sum_empty] at hs
    omega
  have hh : Nat.nth Nat.Prime v ≤ n := by
    rw [hs]
    exact single_le_sum (f := Nat.nth Nat.Prime) (fun _ _ => Nat.zero_le _)
      (mem_Icc.mpr ⟨huv,le_rfl⟩)
  have hv := Nat.add_two_le_nth_prime v
  exact ⟨by change u ≤ n; omega, by change v ≤ n; omega⟩

theorem small_fibers_of_bounded (B : ℕ) (hB : 0 < B)
    (h : ∀ n, f (Nat.nth Nat.Prime) n ≤ B) : H2 := by
  classical
  let D (k : ℕ) : Finset (ℕ × ℕ) := (range k).biUnion fun j =>
    (Ico (2^j) (2^(j+1))) ×ˢ (range (2^(2*k-j)))
  let v (b : ℕ × ℕ) := ∑ i ∈ Icc (b.2+1) (b.2+b.1), Nat.nth Nat.Prime i
  refine ⟨B,hB,Filter.Eventually.frequently (Filter.Eventually.of_forall fun k => ?_)⟩
  change 2 * ((D k).filter (fun b => B < ((D k).filter fun c => v c = v b).card)).card ≤ _
  suffices hempty : ((D k).filter (fun b => B < ((D k).filter fun c => v c = v b).card)) = ∅ by
    rw [hempty]; simp
  apply filter_eq_empty_iff.mpr
  intro b hb
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
  have hlen := (mem_Ico.mp (mem_product.mp hj).1).1
  have hlen' : 0 < (2:ℕ)^j := by positivity
  have hpos : 0 < v b := by
    have hle := single_le_sum (f := Nat.nth Nat.Prime) (fun _ _ => Nat.zero_le _)
              (s := Icc (b.2+1) (b.2+b.1)) (a := b.2+1) (mem_Icc.mpr ⟨le_rfl,by omega⟩)
    have hmore := Nat.add_two_le_nth_prime (b.2+1)
    dsimp [v]; omega
  let E := (D k).filter fun c => v c = v b
  have hc : E.card ≤ f (Nat.nth Nat.Prime) (v b) := by
    change E.card ≤ (intervalRepresentations (Nat.nth Nat.Prime) (v b)).ncard
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun c : ℕ × ℕ => (c.2+1,c.2+c.1)) _ _ (finite_representations hpos)
    · intro c hc
      obtain ⟨hc,he⟩ := mem_filter.mp hc
      obtain ⟨j,_,hmem⟩ := mem_biUnion.mp hc
      have hl := (mem_Ico.mp (mem_product.mp hmem).1).1
      have hp : 0 < (2:ℕ)^j := by positivity
      exact ⟨by omega,by omega,he.symm⟩
    · intro a _ c _ eqs
      have h₁ := congrArg Prod.fst eqs
      have h₂ := congrArg Prod.snd eqs
      dsimp at h₁ h₂
      exact Prod.ext (by omega) (by omega)
  exact not_lt_of_ge (hc.trans (h _))

/-- At least one of the two prime variants holds. -/
theorem density_or_unbounded :
    0 < {n : ℕ | (intervalRepresentations (Nat.nth Nat.Prime) n).Nonempty}.upperDensity ∨
    atTop.limsup (fun n => (f (Nat.nth Nat.Prime) n : ℕ∞)) = ⊤ := by
  classical
  by_cases he : atTop.limsup (fun n => (f (Nat.nth Nat.Prime) n : ℕ∞)) = ⊤
  · exact Or.inr he
  obtain ⟨m,hm⟩ := ENat.exists_nat_gt he
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hm)
  let B := m+1+∑ n ∈ range n₀, f (Nat.nth Nat.Prime) n
  apply Or.inl
  apply OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1.main dyadic_prime_bound
  apply small_fibers_of_bounded B (by dsimp [B]; omega)
  intro n
  by_cases hh : n < n₀
  · have hs := single_le_sum (f := f (Nat.nth Nat.Prime)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hh)
    dsimp [B]; omega
  · have hl : f (Nat.nth Nat.Prime) n < m := by exact_mod_cast hn n (by omega)
    dsimp [B]; omega

end OMA.PrimeIntervals

theorem OMA.solution : OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1.H1 :=
  OMA.PrimeIntervals.dyadic_prime_bound
