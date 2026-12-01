import OMAStatements.S_oeis_a357097


namespace Harvest.Wythoff


noncomputable def shift (n : ℕ) : ℕ :=
  (⌊Real.goldenRatio * (n : ℝ) + Real.goldenRatio - 1⌋ : ℤ).toNat

lemma shift_cast (n : ℕ) : (shift n : ℤ) = ⌊Real.goldenRatio * (n : ℝ) + Real.goldenRatio - 1⌋ := by
  apply Int.toNat_of_nonneg
  apply Int.floor_nonneg.mpr
  nlinarith [Real.one_lt_goldenRatio,
    mul_nonneg Real.goldenRatio_pos.le (Nat.cast_nonneg (α := ℝ) n)]

lemma shift_bounds (n : ℕ) :
    Real.goldenRatio - 2 < (shift n : ℝ) - Real.goldenRatio * n ∧
    (shift n : ℝ) - Real.goldenRatio * n < Real.goldenRatio - 1 := by
  have hcast : (shift n : ℝ) = (⌊Real.goldenRatio * (n : ℝ) + Real.goldenRatio - 1⌋ : ℤ) := by
    exact_mod_cast shift_cast n
  have hl := Int.floor_le (Real.goldenRatio * (n : ℝ) + Real.goldenRatio - 1)
  have hu := Int.lt_floor_add_one (Real.goldenRatio * (n : ℝ) + Real.goldenRatio - 1)
  have hi : Irrational (Real.goldenRatio * (n : ℝ) + Real.goldenRatio - 1) := by
    have h := Real.goldenRatio_irrational.mul_natCast (show n + 1 ≠ 0 by omega)
    have h' := h.sub_intCast 1
    convert h' using 1 <;> push_cast <;> ring
  have hne : (⌊Real.goldenRatio * (n : ℝ) + Real.goldenRatio - 1⌋ : ℤ) ≠ Real.goldenRatio * (n : ℝ) + Real.goldenRatio - 1 :=
    fun he => hi.ne_int _ he.symm
  rw [hcast]
  constructor
  · linarith
  · have := lt_of_le_of_ne hl hne
    linarith

lemma shift_ge (n : ℕ) : n ≤ shift n := by
  apply Int.ofNat_le.mp
  rw [shift_cast]
  apply Int.le_floor.mpr
  push_cast
  nlinarith [Real.one_lt_goldenRatio,
    mul_nonneg (sub_nonneg.mpr Real.one_lt_goldenRatio.le)
      (Nat.cast_nonneg (α := ℝ) n)]

lemma shift_pos {n : ℕ} (hn : 0 < n) : 0 < shift n := hn.trans_le (shift_ge n)

lemma strip_product {x y : ℝ}
    (hx : Real.goldenRatio - 2 < x ∧ x < Real.goldenRatio - 1)
    (hy : Real.goldenRatio - 2 < y ∧ y < Real.goldenRatio - 1) :
    Real.goldenRatio - 2 < x * y ∧ x * y < Real.goldenRatio - 1 := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hφsq := Real.goldenRatio_sq
  have hsmall : (Real.goldenRatio - 1) ^ 2 < Real.goldenRatio - 1 := by nlinarith
  have hneg : Real.goldenRatio - 2 < (Real.goldenRatio - 2) * (Real.goldenRatio - 1) := by nlinarith
  have hboth : (Real.goldenRatio - 2) ^ 2 < Real.goldenRatio - 1 := by nlinarith
  rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
  · constructor
    · nlinarith [mul_nonneg hx0 hy0]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) hy0,
        mul_nonneg (sub_nonneg.mpr hy.2.le) (sub_nonneg.mpr hφ1.le)]
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (neg_nonneg.mpr hy0),
        mul_nonneg (sub_nonneg.mpr hy.1.le) (sub_nonneg.mpr hφ1.le)]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hx0 hy0]
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hy.2.le) (neg_nonneg.mpr hx0),
        mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hφ1.le)]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hx0 hy0]
  · constructor
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos hx0 hy0]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.1.le) (neg_nonneg.mpr hy0),
        mul_nonneg (sub_nonneg.mpr hy.1.le) (sub_nonneg.mpr hφ2.le)]

def pairMul (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 + p.2 * q.2,
   p.1 * q.2 + p.2 * q.1 - p.2 * q.2)

noncomputable def lift (n : ℕ) : ℤ × ℤ := (shift n, n)

noncomputable def circle (x y : ℕ) : ℕ :=
  ((shift x : ℤ) * y + x * shift y - x * y).toNat

lemma circle_cast (x y : ℕ) :
    (circle x y : ℤ) = (shift x : ℤ) * y + x * shift y - x * y := by
  apply Int.toNat_of_nonneg
  have hx : (x : ℤ) ≤ shift x := by exact_mod_cast shift_ge x
  have hy : (y : ℤ) ≤ shift y := by exact_mod_cast shift_ge y
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (Int.natCast_nonneg y),
    mul_nonneg (Int.natCast_nonneg x) (Int.natCast_nonneg (shift y))]

lemma circle_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : 0 < circle x y := by
  have hx' : (x : ℤ) ≤ shift x := by exact_mod_cast shift_ge x
  have hy' : (y : ℤ) ≤ shift y := by exact_mod_cast shift_ge y
  have hc := circle_cast x y
  have hxy : (0 : ℤ) < x * y := by exact_mod_cast Nat.mul_pos hx hy
  have hnon := mul_nonneg (sub_nonneg.mpr hx') (Int.natCast_nonneg y)
  have hnon' := mul_nonneg (Int.natCast_nonneg x) (sub_nonneg.mpr hy')
  exact_mod_cast (show (0 : ℤ) < circle x y by nlinarith)

theorem lift_circle (x y : ℕ) : lift (circle x y) = pairMul (lift x) (lift y) := by
  apply Prod.ext
  · change (shift (circle x y) : ℤ) = (shift x : ℤ) * shift y + x * y
    rw [shift_cast]
    apply Int.floor_eq_iff.mpr
    have h := strip_product (shift_bounds x) (shift_bounds y)
    have hc : (circle x y : ℝ) = (shift x : ℝ) * y + x * shift y - x * y := by
      exact_mod_cast circle_cast x y
    have he : ((shift x : ℝ) * shift y + x * y) - Real.goldenRatio * circle x y =
        ((shift x : ℝ) - Real.goldenRatio * x) * ((shift y : ℝ) - Real.goldenRatio * y) := by
      rw [hc]
      linear_combination -(x : ℝ) * y * Real.goldenRatio_sq
    push_cast
    constructor <;> linarith [h.1, h.2]
  · exact circle_cast x y

end Harvest.Wythoff



namespace Harvest.Wythoff


def FibLike (f : ℤ → ℤ) : Prop := ∀ k, f (k + 1) = f k + f (k - 1)

def seq (p : ℤ × ℤ) (k : ℤ) : ℤ :=
  Int.fib k * p.1 + Int.fib (k - 1) * p.2

def translate (p : ℤ × ℤ) (k : ℤ) : ℤ × ℤ := (seq p (k + 1), seq p k)

lemma seq_rec (p : ℤ × ℤ) : FibLike (seq p) := by
  intro k
  have h₁ := Int.fib_add_two (k - 1)
  have h₂ := Int.fib_add_two (k - 2)
  rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at h₁
  rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at h₂
  simp only [seq, show k + 1 - 1 = k by omega, show k - 1 - 1 = k - 2 by omega]
  linear_combination p.1 * h₁ + p.2 * h₂

@[simp] lemma seq_zero (p : ℤ × ℤ) : seq p 0 = p.2 := by norm_num [seq, Int.fib]
@[simp] lemma seq_one (p : ℤ × ℤ) : seq p 1 = p.1 := by norm_num [seq, Int.fib]
@[simp] lemma translate_zero (p : ℤ × ℤ) : translate p 0 = p := by simp [translate]

lemma translate_step (p : ℤ × ℤ) (k : ℤ) :
    translate p (k + 1) = ((translate p k).1 + (translate p k).2, (translate p k).1) := by
  have h := seq_rec p (k + 1)
  simp only [FibLike, show k + 1 - 1 = k by omega] at h
  ext <;> simp only [translate, h]

lemma fiblike_ext {f g : ℤ → ℤ} (hf : FibLike f) (hg : FibLike g)
    (hzero : f 0 = g 0) (hone : f 1 = g 1) (k : ℤ) : f k = g k := by
  suffices h : f k = g k ∧ f (k + 1) = g (k + 1) from h.1
  induction k using Int.induction_on with
  | zero => exact ⟨hzero, hone⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [hf (n + 1), hg (n + 1)]
    simpa only [show (n : ℤ) + 1 - 1 = n by omega, ih.1, ih.2]
  | pred n ih =>
    refine ⟨?_, ?_⟩
    · have h₁ := hf (-(n : ℤ))
      have h₂ := hg (-(n : ℤ))
      rw [ih.1, ih.2] at h₁
      omega
    · simpa using ih.1

lemma seq_shift (p : ℤ × ℤ) (k l : ℤ) :
    seq (translate p k) l = seq p (l + k) := by
  have hrec : FibLike (fun j => seq p (j + k)) := by
    intro j
    simpa only [show j + 1 + k = j + k + 1 by omega,
      show j - 1 + k = j + k - 1 by omega] using seq_rec p (j + k)
  apply fiblike_ext (seq_rec _) hrec ?_ ?_ l
  · simp [translate]
  · simp [translate, add_comm]

lemma translate_add (p : ℤ × ℤ) (k l : ℤ) :
    translate (translate p k) l = translate p (k + l) := by
  apply Prod.ext
  · change seq (translate p k) (l + 1) = seq p (k + l + 1)
    rw [seq_shift]
    congr 1
    omega
  · change seq (translate p k) l = seq p (k + l)
    rw [seq_shift, add_comm l k]

lemma pairMul_comm (p q : ℤ × ℤ) : pairMul p q = pairMul q p := by
  ext <;> simp [pairMul] <;> ring

lemma translate_mul (p q : ℤ × ℤ) (k : ℤ) :
    translate (pairMul p q) k = pairMul (translate p k) q := by
  have h := Int.fib_add_two (k - 1)
  rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at h
  ext <;> simp only [translate, seq, pairMul, show k + 1 - 1 = k by omega]
  · linear_combination p.2 * q.2 * h
  · linear_combination -p.1 * q.2 * h

lemma translate_mul_both (p q : ℤ × ℤ) (k l : ℤ) :
    pairMul (translate p k) (translate q l) = translate (pairMul p q) (k + l) := by
  rw [← translate_mul, pairMul_comm p (translate q l), ← translate_mul,
    pairMul_comm q p, translate_add]
  congr 1
  omega

noncomputable def delta (p : ℤ × ℤ) : ℝ := p.1 - Real.goldenRatio * p.2
noncomputable def gamma (p : ℤ × ℤ) : ℝ := p.1 + (Real.goldenRatio - 1) * p.2

lemma delta_step (p : ℤ × ℤ) (k : ℤ) :
    delta (translate p (k + 1)) = (1 - Real.goldenRatio) * delta (translate p k) := by
  rw [translate_step]
  simp only [delta, Int.cast_add]
  linear_combination (-(translate p k).2 : ℝ) * Real.goldenRatio_sq

lemma gamma_step (p : ℤ × ℤ) (k : ℤ) :
    gamma (translate p (k + 1)) = Real.goldenRatio * gamma (translate p k) := by
  rw [translate_step]
  simp only [gamma, Int.cast_add]
  linear_combination (-(translate p k).2 : ℝ) * Real.goldenRatio_sq

lemma scaled_from_zero (f : ℤ → ℝ) (c : ℝ) (hc : c ≠ 0)
    (step : ∀ k, f (k + 1) = c * f k) (k : ℤ) : f k = f 0 * c ^ k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [step, ih, zpow_add_one₀ hc]; ring
  | pred n ih =>
    let j : ℤ := -(n : ℤ) - 1
    have hj : j + 1 = -(n : ℤ) := by dsimp [j]; omega
    change f j = f 0 * c ^ j
    apply mul_left_cancel₀ hc
    calc
      c * f j = f (j + 1) := (step j).symm
      _ = f 0 * c ^ (j + 1) := by simpa only [hj] using ih
      _ = c * (f 0 * c ^ j) := by rw [zpow_add_one₀ hc]; ring

lemma phi_inv : Real.goldenRatio - 1 = Real.goldenRatio⁻¹ := by
  rw [← one_div]
  apply (eq_div_iff Real.goldenRatio_ne_zero).mpr
  nlinarith [Real.goldenRatio_sq]

lemma delta_translate (p : ℤ × ℤ) (k : ℤ) :
    delta (translate p k) = delta p * (1 - Real.goldenRatio) ^ k := by
  simpa using scaled_from_zero (fun k => delta (translate p k)) (1 - Real.goldenRatio)
    (by linarith [Real.one_lt_goldenRatio]) (delta_step p) k

lemma gamma_translate (p : ℤ × ℤ) (k : ℤ) :
    gamma (translate p k) = gamma p * Real.goldenRatio ^ k := by
  simpa using scaled_from_zero (fun k => gamma (translate p k)) Real.goldenRatio
    Real.goldenRatio_ne_zero (gamma_step p) k

lemma delta_even (p : ℤ × ℤ) (t : ℤ) :
    delta (translate p (2 * t)) = delta p / (Real.goldenRatio ^ 2 : ℝ) ^ t := by
  rw [delta_translate, zpow_mul, zpow_ofNat,
    show 1 - Real.goldenRatio = -Real.goldenRatio⁻¹ by linarith [phi_inv], neg_sq, inv_pow, inv_zpow, div_eq_mul_inv]

lemma gamma_translate_pos {p : ℤ × ℤ} (h : 0 < gamma p) (k : ℤ) :
    0 < gamma (translate p k) := by
  rw [gamma_translate]
  exact mul_pos h (zpow_pos Real.goldenRatio_pos _)

lemma delta_ne_zero {p : ℤ × ℤ} (h : 0 < gamma p) : delta p ≠ 0 := by
  intro he
  by_cases hk : p.2 = 0
  · simp [delta, gamma, hk] at he h
    linarith
  · have hi := Real.goldenRatio_irrational.mul_intCast hk
    exact hi.ne_int p.1 (by dsimp [delta] at he; linarith)

noncomputable def seed (r : ℕ) : ℤ × ℤ := (⌊((r : ℝ) + 1) * Real.goldenRatio⌋, r)

lemma seed_window (r : ℕ) : delta (seed r) ∈ Set.Ioc (Real.goldenRatio - 1) Real.goldenRatio := by
  have hl := Int.floor_le (((r : ℝ) + 1) * Real.goldenRatio)
  have hu := Int.lt_floor_add_one (((r : ℝ) + 1) * Real.goldenRatio)
  dsimp [delta, seed]
  push_cast
  constructor <;> linarith

lemma seed_gamma (r : ℕ) : 0 < gamma (seed r) := by
  have h := (seed_window r).1
  dsimp [delta, gamma, seed] at *
  push_cast at *
  nlinarith [Real.one_lt_goldenRatio,
    mul_nonneg (show 0 ≤ 2 * Real.goldenRatio - 1 by linarith [Real.one_lt_goldenRatio])
      (Nat.cast_nonneg (α := ℝ) r)]

lemma seed_of_window {p : ℤ × ℤ}
    (hd : delta p ∈ Set.Ioc (Real.goldenRatio - 1) Real.goldenRatio) (hg : 0 < gamma p) :
    ∃ r : ℕ, p = seed r := by
  have hx : 0 ≤ p.2 := by
    by_contra! hneg
    have hx' : (p.2 : ℝ) ≤ -1 := by exact_mod_cast (show p.2 ≤ -1 by omega)
    have hm := mul_le_mul_of_nonneg_left hx'
      (show 0 ≤ 2 * Real.goldenRatio - 1 by linarith [Real.one_lt_goldenRatio])
    dsimp [delta, gamma] at *
    nlinarith [hd.2, Real.one_lt_goldenRatio]
  refine ⟨p.2.toNat, ?_⟩
  have hc := Int.toNat_of_nonneg hx
  apply Prod.ext
  · change p.1 = ⌊((p.2.toNat : ℝ) + 1) * Real.goldenRatio⌋
    rw [show (p.2.toNat : ℝ) = (p.2 : ℝ) by exact_mod_cast hc]
    symm
    apply Int.floor_eq_iff.mpr
    dsimp [delta] at hd
    constructor <;> nlinarith [hd.1, hd.2]
  · exact hc.symm

lemma window_scale : (Real.goldenRatio - 1) * Real.goldenRatio ^ 2 = Real.goldenRatio := by
  nlinarith [Real.goldenRatio_sq]

lemma phi_sq_gt_one : 1 < Real.goldenRatio ^ 2 := by
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

lemma window_iff (p : ℤ × ℤ) (t : ℤ) :
    delta (translate p (2 * t)) ∈ Set.Ioc (Real.goldenRatio - 1) Real.goldenRatio ↔
      delta p / (Real.goldenRatio - 1) ∈ Set.Ioc ((Real.goldenRatio ^ 2 : ℝ) ^ t) ((Real.goldenRatio ^ 2 : ℝ) ^ (t + 1)) := by
  have hb : 0 < (Real.goldenRatio ^ 2 : ℝ) ^ t := zpow_pos (pow_pos Real.goldenRatio_pos _) _
  have hc : 0 < Real.goldenRatio - 1 := by linarith [Real.one_lt_goldenRatio]
  simp only [Set.mem_Ioc, delta_even, zpow_add_one₀ (pow_ne_zero _ Real.goldenRatio_ne_zero),
    lt_div_iff₀, div_le_iff₀, hb, hc]
  rw [mul_comm ((Real.goldenRatio ^ 2 : ℝ) ^ t) (Real.goldenRatio - 1)]
  have hh : (Real.goldenRatio ^ 2 : ℝ) ^ t * Real.goldenRatio ^ 2 * (Real.goldenRatio - 1) = Real.goldenRatio * (Real.goldenRatio ^ 2 : ℝ) ^ t := by
    rw [mul_assoc, mul_comm (Real.goldenRatio ^ 2) (Real.goldenRatio - 1), window_scale, mul_comm]
  rw [hh]

lemma unique_even_window {p : ℤ × ℤ} (hp : 0 < delta p) :
    ∃! t : ℤ, delta (translate p (2 * t)) ∈ Set.Ioc (Real.goldenRatio - 1) Real.goldenRatio := by
  have hδ : 0 < delta p / (Real.goldenRatio - 1) := div_pos hp (by linarith [Real.one_lt_goldenRatio])
  obtain ⟨t, ht⟩ := exists_mem_Ioc_zpow hδ phi_sq_gt_one
  refine ⟨t, (window_iff p t).mpr ht, fun q hq => ?_⟩
  have hq' := (window_iff p q).mp hq
  rcases lt_trichotomy q t with h | h | h
  · have hh := zpow_le_zpow_right₀ phi_sq_gt_one.le (show q + 1 ≤ t by omega)
    exact ((ht.1.trans_le hq'.2).not_ge hh).elim
  · exact h
  · have hh := zpow_le_zpow_right₀ phi_sq_gt_one.le (show t + 1 ≤ q by omega)
    exact ((hq'.1.trans_le ht.2).not_ge hh).elim

lemma window_is_even {p : ℤ × ℤ} (hp : 0 < delta p) (k : ℤ)
    (h : delta (translate p k) ∈ Set.Ioc (Real.goldenRatio - 1) Real.goldenRatio) : ∃ t : ℤ, k = 2 * t := by
  rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, by omega⟩
  · rw [ht, delta_step, delta_even] at h
    have hnegative : (1 - Real.goldenRatio) * (delta p / (Real.goldenRatio ^ 2 : ℝ) ^ t) < 0 :=
      mul_neg_of_neg_of_pos (by linarith [Real.one_lt_goldenRatio])
        (div_pos hp (zpow_pos (pow_pos Real.goldenRatio_pos _) _))
    exfalso
    linarith [h.1, Real.one_lt_goldenRatio]

lemma seed_shift_unique (r s : ℕ) (k : ℤ) (heq : translate (seed r) k = seed s) :
    k = 0 ∧ r = s := by
  have hr := seed_window r
  have hs : delta (translate (seed r) k) ∈ Set.Ioc (Real.goldenRatio - 1) Real.goldenRatio := heq ▸ seed_window s
  have hp : 0 < delta (seed r) := by linarith [hr.1, Real.one_lt_goldenRatio]
  obtain ⟨t, ht⟩ := window_is_even hp k hs
  rw [ht] at hs
  obtain ⟨w, _, hw⟩ := unique_even_window hp
  have ht0 : t = 0 := (hw t hs).trans (hw 0 (by simpa using hr)).symm
  have hk : k = 0 := by omega
  rw [hk, translate_zero] at heq
  exact ⟨hk, by have := congrArg Prod.snd heq; simpa [seed] using this⟩

lemma exists_seed_shift_pos {p : ℤ × ℤ} (hg : 0 < gamma p) (hd : 0 < delta p) :
    ∃ r : ℕ, ∃ k : ℤ, translate p k = seed r := by
  obtain ⟨t, ht, _⟩ := unique_even_window hd
  obtain ⟨r, hr⟩ := seed_of_window ht (gamma_translate_pos hg (2 * t))
  exact ⟨r, 2 * t, hr⟩

theorem exists_seed_shift {p : ℤ × ℤ} (hg : 0 < gamma p) :
    ∃ r : ℕ, ∃ k : ℤ, translate p k = seed r := by
  rcases lt_or_gt_of_ne (delta_ne_zero hg) with hd | hd
  · have hg' := gamma_translate_pos hg 1
    have hd' : 0 < delta (translate p 1) := by
      have he : delta (translate p 1) = (1 - Real.goldenRatio) * delta p := by
        simpa using delta_step p 0
      rw [he]
      exact mul_pos_of_neg_of_neg (by linarith [Real.one_lt_goldenRatio]) hd
    obtain ⟨r, k, hk⟩ := exists_seed_shift_pos hg' hd'
    exact ⟨r, 1 + k, by simpa only [translate_add] using hk⟩
  · exact exists_seed_shift_pos hg hd

end Harvest.Wythoff


namespace Harvest.Wythoff


lemma gamma_mul (p q : ℤ × ℤ) : gamma (pairMul p q) = gamma p * gamma q := by
  simp only [gamma, pairMul, Int.cast_add, Int.cast_mul, Int.cast_sub]
  linear_combination -(p.2 : ℝ) * q.2 * Real.goldenRatio_sq

lemma gamma_mul_pos {p q : ℤ × ℤ} (hp : 0 < gamma p) (hq : 0 < gamma q) :
    0 < gamma (pairMul p q) := by rw [gamma_mul]; exact mul_pos hp hq

lemma lift_gamma {n : ℕ} (hn : 0 < n) : 0 < gamma (lift n) := by
  dsimp [gamma, lift]
  push_cast
  have hs : (0 : ℝ) < shift n := by exact_mod_cast shift_pos hn
  nlinarith [mul_nonneg (show 0 ≤ Real.goldenRatio - 1 by linarith [Real.one_lt_goldenRatio])
    (Nat.cast_nonneg (α := ℝ) n)]

lemma normalization_unique {p : ℤ × ℤ} {r s : ℕ} {k l : ℤ}
    (hr : translate p k = seed r) (hs : translate p l = seed s) : r = s := by
  apply (seed_shift_unique r s (l - k) ?_).2
  rw [← hr, translate_add]
  convert hs using 1 <;> congr 1 <;> omega

noncomputable def rowIndex (p : ℤ × ℤ) : ℕ :=
  sInf {r : ℕ | ∃ k : ℤ, translate p k = seed r}

lemma rowIndex_spec {p : ℤ × ℤ} (hp : 0 < gamma p) :
    ∃ k : ℤ, translate p k = seed (rowIndex p) := by
  exact Nat.sInf_mem (exists_seed_shift hp)

lemma rowIndex_eq {p : ℤ × ℤ} (hp : 0 < gamma p) {r : ℕ} {k : ℤ}
    (hk : translate p k = seed r) : rowIndex p = r := by
  obtain ⟨l, hl⟩ := rowIndex_spec hp
  exact normalization_unique hl hk

lemma rowIndex_translate {p : ℤ × ℤ} (hp : 0 < gamma p) (k : ℤ) :
    rowIndex (translate p k) = rowIndex p := by
  obtain ⟨l, hl⟩ := rowIndex_spec hp
  apply rowIndex_eq (gamma_translate_pos hp k) (k := l - k)
  rw [translate_add]
  convert hl using 1 <;> congr 1 <;> omega

@[simp] lemma rowIndex_seed (r : ℕ) : rowIndex (seed r) = r :=
  rowIndex_eq (seed_gamma r) (translate_zero _)

def InRow (p : ℤ × ℤ) (r : ℕ) : Prop := ∃ k : ℤ, translate (seed r) k = p

lemma inRow_iff {p : ℤ × ℤ} (hp : 0 < gamma p) (r : ℕ) :
    InRow p r ↔ rowIndex p = r := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [rowIndex_translate (seed_gamma r), rowIndex_seed]
  · intro h
    obtain ⟨k, hk⟩ := rowIndex_spec hp
    refine ⟨-k, ?_⟩
    rw [← h, ← hk, translate_add]
    simp

lemma inRow_gamma {p : ℤ × ℤ} {r : ℕ} (hp : InRow p r) : 0 < gamma p := by
  obtain ⟨k, rfl⟩ := hp
  exact gamma_translate_pos (seed_gamma r) k

noncomputable def rowProduct (r s : ℕ) : ℕ := rowIndex (pairMul (seed r) (seed s))

theorem rowProduct_characterization (r s : ℕ) :
    ∀ p q : ℤ × ℤ, InRow p r → InRow q s →
      InRow (pairMul p q) (rowProduct r s) := by
  rintro p q ⟨k, rfl⟩ ⟨l, rfl⟩
  rw [translate_mul_both]
  apply (inRow_iff (gamma_translate_pos
    (gamma_mul_pos (seed_gamma r) (seed_gamma s)) (k + l)) _).mpr
  exact rowIndex_translate (gamma_mul_pos (seed_gamma r) (seed_gamma s)) _

theorem rowProduct_unique (r s z : ℕ)
    (hz : ∀ p q : ℤ × ℤ, InRow p r → InRow q s → InRow (pairMul p q) z) :
    z = rowProduct r s := by
  have h := hz (seed r) (seed s) ⟨0, translate_zero _⟩ ⟨0, translate_zero _⟩
  exact ((inRow_iff (gamma_mul_pos (seed_gamma r) (seed_gamma s)) z).mp h).symm

theorem rowIndex_mul {p q : ℤ × ℤ} (hp : 0 < gamma p) (hq : 0 < gamma q) :
    rowIndex (pairMul p q) = rowProduct (rowIndex p) (rowIndex q) := by
  apply (inRow_iff (gamma_mul_pos hp hq) _).mp
  apply rowProduct_characterization
  · exact (inRow_iff hp _).mpr rfl
  · exact (inRow_iff hq _).mpr rfl

lemma seed_window_strict (r : ℕ) : Real.goldenRatio - 1 < delta (seed r) ∧ delta (seed r) < Real.goldenRatio := by
  refine ⟨(seed_window r).1, ?_⟩
  have hl := Int.floor_le (((r : ℝ) + 1) * Real.goldenRatio)
  have hi : Irrational (((r : ℝ) + 1) * Real.goldenRatio) := by
    convert Real.goldenRatio_irrational.natCast_mul (show r + 1 ≠ 0 by omega) using 1
    push_cast
    ring
  have hn : (⌊((r : ℝ) + 1) * Real.goldenRatio⌋ : ℤ) ≠ ((r : ℝ) + 1) * Real.goldenRatio :=
    fun he => hi.ne_int _ he.symm
  have hlt := lt_of_le_of_ne hl hn
  dsimp [delta, seed]
  push_cast
  linarith

lemma even_strip_bound (r : ℕ) (t : ℤ) :
    delta (translate (seed r) (2 * t)) < Real.goldenRatio - 1 ↔ 1 ≤ t := by
  have hd := seed_window_strict r
  have hb : 0 < (Real.goldenRatio ^ 2 : ℝ) ^ t := zpow_pos (pow_pos Real.goldenRatio_pos _) _
  rw [delta_even, div_lt_iff₀ hb]
  constructor
  · intro h
    by_contra! ht
    have hpow : (Real.goldenRatio ^ 2 : ℝ) ^ t ≤ 1 := by
      simpa using zpow_le_zpow_right₀ phi_sq_gt_one.le (show t ≤ 0 by omega)
    nlinarith [Real.one_lt_goldenRatio]
  · intro ht
    have hpow : Real.goldenRatio ^ 2 ≤ (Real.goldenRatio ^ 2 : ℝ) ^ t := by
      simpa using zpow_le_zpow_right₀ phi_sq_gt_one.le ht
    have hm := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ Real.goldenRatio - 1 by linarith [Real.one_lt_goldenRatio])
    rw [window_scale] at hm
    linarith

theorem row_strip_iff (r : ℕ) (k : ℤ) :
    (Real.goldenRatio - 2 < delta (translate (seed r) k) ∧
      delta (translate (seed r) k) < Real.goldenRatio - 1) ↔ 2 ≤ k := by
  have hd := seed_window_strict r
  have hpos : 0 < delta (seed r) := by linarith [Real.one_lt_goldenRatio]
  rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hk : k = 2 * t := by omega
    rw [hk]
    have hp : 0 < delta (translate (seed r) (2 * t)) := by
      rw [delta_even]
      exact div_pos hpos (zpow_pos (pow_pos Real.goldenRatio_pos _) _)
    constructor
    · intro h
      have := (even_strip_bound r t).mp h.2
      omega
    · intro h
      exact ⟨by linarith [Real.goldenRatio_lt_two], (even_strip_bound r t).mpr (by omega)⟩
  · have hk : k = 2 * t + 1 := by omega
    rw [hk, delta_step]
    have hp : 0 < delta (translate (seed r) (2 * t)) := by
      rw [delta_even]
      exact div_pos hpos (zpow_pos (pow_pos Real.goldenRatio_pos _) _)
    have he : (1 - Real.goldenRatio) * (Real.goldenRatio - 1) = Real.goldenRatio - 2 := by nlinarith [Real.goldenRatio_sq]
    have hequiv : Real.goldenRatio - 2 < (1 - Real.goldenRatio) * delta (translate (seed r) (2 * t)) ↔
        delta (translate (seed r) (2 * t)) < Real.goldenRatio - 1 := by
      rw [← he]
      exact mul_lt_mul_left_of_neg (by linarith [Real.one_lt_goldenRatio])
    rw [hequiv]
    constructor
    · intro h
      have := (even_strip_bound r t).mp h.1
      omega
    · intro h
      refine ⟨(even_strip_bound r t).mpr (by omega), ?_⟩
      have := mul_neg_of_neg_of_pos (show 1 - Real.goldenRatio < 0 by linarith [Real.one_lt_goldenRatio]) hp
      linarith [Real.one_lt_goldenRatio]

lemma pair_eq_lift {p : ℤ × ℤ} {n : ℕ} (hn : p.2 = n)
    (hd : Real.goldenRatio - 2 < delta p ∧ delta p < Real.goldenRatio - 1) : p = lift n := by
  apply Prod.ext
  · change p.1 = (shift n : ℤ)
    rw [shift_cast]
    symm
    apply Int.floor_eq_iff.mpr
    dsimp [delta] at hd
    rw [hn] at hd
    push_cast at hd
    constructor <;> linarith [hd.1, hd.2]
  · exact hn

noncomputable def para (n : ℕ) : ℕ := rowIndex (lift n)

noncomputable def eW (r : ℕ) (k : ℤ) : ℤ := seq (seed r) k

@[simp] lemma eW_zero (r : ℕ) : eW r 0 = r := by simp [eW, seed]
@[simp] lemma eW_one (r : ℕ) : eW r 1 = ⌊((r : ℝ) + 1) * Real.goldenRatio⌋ := by simp [eW, seed]
lemma eW_recurrence (r : ℕ) (k : ℤ) : eW r (k + 2) = eW r (k + 1) + eW r k := by
  simpa only [eW, show k + 1 + 1 = k + 2 by omega,
    show k + 1 - 1 = k by omega] using seq_rec (seed r) (k + 1)

theorem para_iff (n r : ℕ) (hn : 0 < n) :
    para n = r ↔ ∃ k : ℤ, 2 ≤ k ∧ eW r k = n := by
  constructor
  · intro h
    have hin : InRow (lift n) r := (inRow_iff (lift_gamma hn) r).mpr h
    obtain ⟨k, hk⟩ := hin
    refine ⟨k, (row_strip_iff r k).mp ?_, ?_⟩
    · rw [hk]
      simpa [delta, lift] using shift_bounds n
    · exact congrArg Prod.snd hk
  · rintro ⟨k, hk, he⟩
    have hp : translate (seed r) k = lift n := pair_eq_lift he ((row_strip_iff r k).mpr hk)
    exact (inRow_iff (lift_gamma hn) r).mp ⟨k, hp⟩

theorem row_homomorphism (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    rowProduct (para x) (para y) = para (circle x y) := by
  unfold para
  rw [lift_circle]
  exact (rowIndex_mul (lift_gamma hx) (lift_gamma hy)).symm

end Harvest.Wythoff



namespace Harvest.Wythoff

open scoped BigOperators

private lemma conjugate_abs (n : ℕ) : |Real.goldenConj ^ n| = (-Real.goldenConj) ^ n := by
  rw [abs_pow, abs_of_neg Real.goldenConj_neg]

private lemma conjugate_series_constants :
    Real.goldenConj ^ 2 * (1 - Real.goldenConj)⁻¹ = -(Real.goldenConj ^ 3) ∧
    (-Real.goldenConj) ^ 2 * (1 - -Real.goldenConj)⁻¹ = 1 ∧ Real.goldenConj ^ 3 = 2 * Real.goldenConj + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.one_sub_goldenRatio, Real.inv_goldenRatio]
    ring
  · have h : (-Real.goldenConj) ^ 2 = 1 - -Real.goldenConj := by nlinarith [Real.goldenConj_sq]
    rw [h]
    apply mul_inv_cancel₀
    linarith [Real.neg_one_lt_goldenConj]
  · have h := congrArg (fun x : ℝ => Real.goldenConj * x) Real.goldenConj_sq
    nlinarith [Real.goldenConj_sq]

private lemma positive_error_hasSum :
    HasSum (fun n : ℕ => (Real.goldenConj ^ (n + 2) + (-Real.goldenConj) ^ (n + 2)) / 2) (Real.goldenRatio - 1) := by
  have hψ : |Real.goldenConj| < 1 := by
    rw [abs_of_neg Real.goldenConj_neg]
    linarith [Real.neg_one_lt_goldenConj]
  have hq : |-Real.goldenConj| < 1 := by simpa only [abs_neg] using hψ
  have ha := (hasSum_geometric_of_abs_lt_one hψ).mul_left (Real.goldenConj ^ 2)
  have hb := (hasSum_geometric_of_abs_lt_one hq).mul_left ((-Real.goldenConj) ^ 2)
  have h := (ha.add hb).div_const (2 : ℝ)
  have hc : (Real.goldenConj ^ 2 * (1 - Real.goldenConj)⁻¹ + (-Real.goldenConj) ^ 2 * (1 - -Real.goldenConj)⁻¹) / 2 = Real.goldenRatio - 1 := by
    rw [conjugate_series_constants.1, conjugate_series_constants.2.1,
      conjugate_series_constants.2.2]
    linarith [Real.goldenRatio_add_goldenConj]
  rw [hc] at h
  apply h.congr
  intro n
  simp only [pow_add]
  ring

private lemma negative_error_hasSum :
    HasSum (fun n : ℕ => ((-Real.goldenConj) ^ (n + 2) - Real.goldenConj ^ (n + 2)) / 2) (2 - Real.goldenRatio) := by
  have hψ : |Real.goldenConj| < 1 := by
    rw [abs_of_neg Real.goldenConj_neg]
    linarith [Real.neg_one_lt_goldenConj]
  have hq : |-Real.goldenConj| < 1 := by simpa only [abs_neg] using hψ
  have ha := (hasSum_geometric_of_abs_lt_one hψ).mul_left (Real.goldenConj ^ 2)
  have hb := (hasSum_geometric_of_abs_lt_one hq).mul_left ((-Real.goldenConj) ^ 2)
  have h := (hb.sub ha).div_const (2 : ℝ)
  have hc : ((-Real.goldenConj) ^ 2 * (1 - -Real.goldenConj)⁻¹ - Real.goldenConj ^ 2 * (1 - Real.goldenConj)⁻¹) / 2 = 2 - Real.goldenRatio := by
    rw [conjugate_series_constants.1, conjugate_series_constants.2.1,
      conjugate_series_constants.2.2]
    linarith [Real.goldenRatio_add_goldenConj]
  rw [hc] at h
  apply h.congr
  intro n
  simp only [pow_add]
  ring

private lemma finite_conjugate_bounds (s : Finset ℕ) :
    Real.goldenRatio - 2 ≤ ∑ i ∈ s, Real.goldenConj ^ (i + 2) ∧
    (∑ i ∈ s, Real.goldenConj ^ (i + 2)) ≤ Real.goldenRatio - 1 := by
  have habs (i : ℕ) := le_abs_self (Real.goldenConj ^ (i + 2))
  have hneg (i : ℕ) := neg_abs_le (Real.goldenConj ^ (i + 2))
  simp only [conjugate_abs] at habs hneg
  have hp := sum_le_hasSum s
    (fun i _ => (show 0 ≤ (Real.goldenConj ^ (i + 2) + (-Real.goldenConj) ^ (i + 2)) / 2 by
      linarith [hneg i])) positive_error_hasSum
  have hm := sum_le_hasSum s
    (fun i _ => (show 0 ≤ ((-Real.goldenConj) ^ (i + 2) - Real.goldenConj ^ (i + 2)) / 2 by
      linarith [habs i])) negative_error_hasSum
  have hpu : (∑ i ∈ s, Real.goldenConj ^ (i + 2)) ≤
      ∑ i ∈ s, (Real.goldenConj ^ (i + 2) + (-Real.goldenConj) ^ (i + 2)) / 2 := by
    apply Finset.sum_le_sum
    intro i hi
    linarith [habs i]
  have hml : (∑ i ∈ s, -Real.goldenConj ^ (i + 2)) ≤
      ∑ i ∈ s, ((-Real.goldenConj) ^ (i + 2) - Real.goldenConj ^ (i + 2)) / 2 := by
    apply Finset.sum_le_sum
    intro i hi
    linarith [hneg i]
  rw [Finset.sum_neg_distrib] at hml
  constructor <;> linarith

private lemma zeckendorf_nodup_min (n : ℕ) :
    n.zeckendorf.Nodup ∧ ∀ i ∈ n.zeckendorf, 2 ≤ i := by
  letI : IsTrans ℕ (fun a b => b + 2 ≤ a) := ⟨by
    intro a b c hab hbc
    omega⟩
  have h := Nat.isZeckendorfRep_zeckendorf n
  rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append] at h
  refine ⟨h.1.imp (fun {a b} hab => ?_), ?_⟩
  · omega
  · intro i hi
    have := h.2.2 i hi 0 (by simp)
    omega

theorem zeckendorf_shift (n : ℕ) :
    (n.zeckendorf.map (fun i => Nat.fib (i + 1))).sum = shift n := by
  have hrep := zeckendorf_nodup_min n
  let s := n.zeckendorf.toFinset.image (fun i => i - 2)
  have heq : (∑ i ∈ s, Real.goldenConj ^ (i + 2)) =
      (n.zeckendorf.map (fun i => Real.goldenConj ^ i)).sum := by
    dsimp [s]
    rw [Finset.sum_image]
    · rw [← List.sum_toFinset _ hrep.1]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.sub_add_cancel (hrep.2 i (List.mem_toFinset.mp hi))]
    · intro i hi j hj hij
      have hi' := hrep.2 i (List.mem_toFinset.mp hi)
      have hj' := hrep.2 j (List.mem_toFinset.mp hj)
      dsimp only at hij
      omega
  have hb := finite_conjugate_bounds s
  rw [heq] at hb
  have herr :
      ((n.zeckendorf.map (fun i => Nat.fib (i + 1))).sum : ℝ) - Real.goldenRatio * n =
      (n.zeckendorf.map (fun i => Real.goldenConj ^ i)).sum := by
    have hlist (l : List ℕ) :
        ((l.map (fun i => Nat.fib (i + 1))).sum : ℝ) - Real.goldenRatio * (l.map Nat.fib).sum =
        (l.map (fun i => Real.goldenConj ^ i)).sum := by
      induction l with
      | nil => simp
      | cons i l ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add] at *
        linarith [Real.fib_succ_sub_goldenRatio_mul_fib i]
    simpa only [Nat.sum_zeckendorf_fib] using hlist n.zeckendorf
  rw [← herr] at hb
  have hstrict : Real.goldenRatio - 2 <
      ((n.zeckendorf.map (fun i => Nat.fib (i + 1))).sum : ℝ) - Real.goldenRatio * n := by
    apply lt_of_le_of_ne hb.1
    intro he
    have hi := Real.goldenRatio_irrational.mul_natCast (show n + 1 ≠ 0 by omega)
    apply hi.ne_int ((n.zeckendorf.map (fun i => Nat.fib (i + 1))).sum + 2)
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Nat.cast_add, Nat.cast_one]
    nlinarith
  apply Int.ofNat_inj.mp
  rw [shift_cast]
  symm
  apply Int.floor_eq_iff.mpr
  simp only [Int.cast_natCast]
  constructor <;> linarith [hb.2]

def knuthProduct (x y : ℕ) : ℕ :=
  (x.zeckendorf.map (fun i =>
    (y.zeckendorf.map (fun j => Nat.fib (i + j))).sum)).sum

private lemma fib_add_cast (i j : ℕ) :
    (Nat.fib (i + j) : ℤ) =
      (Nat.fib (i + 1) : ℤ) * Nat.fib j +
      (Nat.fib i : ℤ) * Nat.fib (j + 1) - Nat.fib i * Nat.fib j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [← Nat.add_assoc, Nat.fib_add]
    rw [show j + 1 + 1 = j + 2 by omega, Nat.fib_add_two]
    push_cast
    ring

private lemma fib_row_sum (i : ℕ) (l : List ℕ) :
    ((l.map (fun j => Nat.fib (i + j))).sum : ℤ) =
      (Nat.fib (i + 1) : ℤ) * (l.map Nat.fib).sum +
      (Nat.fib i : ℤ) * (l.map (fun j => Nat.fib (j + 1))).sum -
      (Nat.fib i : ℤ) * (l.map Nat.fib).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih, fib_add_cast]
    ring

private lemma fib_double_sum (l r : List ℕ) :
    ((l.map (fun i => (r.map (fun j => Nat.fib (i + j))).sum)).sum : ℤ) =
      ((l.map (fun i => Nat.fib (i + 1))).sum : ℤ) * (r.map Nat.fib).sum +
      ((l.map Nat.fib).sum : ℤ) * (r.map (fun j => Nat.fib (j + 1))).sum -
      ((l.map Nat.fib).sum : ℤ) * (r.map Nat.fib).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih, fib_row_sum]
    ring

theorem knuthProduct_cast (x y : ℕ) :
    (knuthProduct x y : ℤ) =
      (shift x : ℤ) * y + x * shift y - x * y := by
  simpa only [knuthProduct, zeckendorf_shift, Nat.sum_zeckendorf_fib] using
    fib_double_sum x.zeckendorf y.zeckendorf

theorem knuthProduct_eq_circle (x y : ℕ) : knuthProduct x y = circle x y := by
  apply Int.ofNat_inj.mp
  rw [knuthProduct_cast, circle_cast]

end Harvest.Wythoff



namespace Harvest.Wythoff

theorem inRow_iff_eW (p : ℤ × ℤ) (r : ℕ) :
    InRow p r ↔ ∃ k : ℤ, (eW r (k + 1), eW r k) = p := Iff.rfl

theorem para_unique (n : ℕ) (hn : 0 < n) :
    ∃! r : ℕ, ∃ k : ℤ, 2 ≤ k ∧ eW r k = n := by
  refine ⟨para n, (para_iff n (para n) hn).mp rfl, ?_⟩
  intro r hr
  exact ((para_iff n r hn).mpr hr).symm

theorem rowProduct_source (r s : ℕ) (m n : ℤ) :
    ∃ k : ℤ,
      (eW (rowProduct r s) (k + 1), eW (rowProduct r s) k) =
        pairMul (eW r (m + 1), eW r m) (eW s (n + 1), eW s n) := by
  exact rowProduct_characterization r s _ _ ⟨m, rfl⟩ ⟨n, rfl⟩

theorem rowProduct_source_unique (r s z : ℕ)
    (hz : ∀ m n : ℤ, ∃ k : ℤ,
      (eW z (k + 1), eW z k) =
        pairMul (eW r (m + 1), eW r m) (eW s (n + 1), eW s n)) :
    z = rowProduct r s := by
  apply rowProduct_unique r s z
  rintro p q ⟨m, rfl⟩ ⟨n, rfl⟩
  exact hz m n

theorem oeis_a357097 (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    rowProduct (para x) (para y) = para (knuthProduct x y) := by
  rw [knuthProduct_eq_circle]
  exact row_homomorphism x y hx hy

end Harvest.Wythoff



namespace Harvest.Wythoff.LTSAdapter

open OMA.S_oeis_a357097 (basePair step sameRow inRow multiply)

@[simp] theorem basePair_eq_seed (r : ℕ) : basePair r = seed r := rfl

@[simp] theorem multiply_eq_pairMul (p q : ℤ × ℤ) : multiply p q = pairMul p q := rfl

@[simp] theorem source_circle_eq (x y : ℕ) :
    OMA.S_oeis_a357097.circle x y = knuthProduct x y := rfl

theorem step_iterate (p : ℤ × ℤ) (n : ℕ) : (step^[n]) p = translate p (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simpa only [step, Nat.cast_add, Nat.cast_one] using (translate_step p (n : ℤ)).symm

theorem sameRow_iff_translate (p q : ℤ × ℤ) :
    sameRow p q ↔ ∃ k : ℤ, translate p k = q := by
  constructor
  · rintro ⟨a, b, hab⟩
    rw [step_iterate, step_iterate] at hab
    refine ⟨(a : ℤ) - b, ?_⟩
    have h := congrArg (fun v => translate v (-(b : ℤ))) hab
    simpa only [translate_add, add_neg_cancel, translate_zero, sub_eq_add_neg] using h
  · rintro ⟨k, hk⟩
    by_cases hpos : 0 ≤ k
    · refine ⟨k.toNat, 0, ?_⟩
      rw [step_iterate, step_iterate, Int.toNat_of_nonneg hpos, Nat.cast_zero, translate_zero]
      exact hk
    · have hneg : 0 ≤ -k := by omega
      refine ⟨0, (-k).toNat, ?_⟩
      rw [step_iterate, step_iterate, Int.toNat_of_nonneg hneg, Nat.cast_zero, translate_zero]
      rw [← hk, translate_add]
      simp

theorem source_inRow_iff_columns (x r : ℕ) :
    inRow x r ↔ ∃ k : ℤ, 2 ≤ k ∧ eW r k = (x : ℤ) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨((k + 2 : ℕ) : ℤ), by omega, ?_⟩
    rw [step_iterate, basePair_eq_seed] at hk
    exact hk
  · rintro ⟨k, hk, he⟩
    refine ⟨(k - 2).toNat, ?_⟩
    rw [step_iterate, basePair_eq_seed]
    change eW r (((k - 2).toNat + 2 : ℕ) : ℤ) = (x : ℤ)
    have hcast := Int.toNat_of_nonneg (show 0 ≤ k - 2 by omega)
    have heq : (((k - 2).toNat + 2 : ℕ) : ℤ) = k := by omega
    rw [heq]
    exact he

theorem source_inRow_iff_para (x r : ℕ) (hx : 0 < x) :
    inRow x r ↔ para x = r :=
  (source_inRow_iff_columns x r).trans (para_iff x r hx).symm

theorem product_sameRow_iff (r s t : ℕ) :
    sameRow (multiply (basePair r) (basePair s)) (basePair t) ↔
      rowProduct r s = t := by
  rw [sameRow_iff_translate, basePair_eq_seed, basePair_eq_seed,
    basePair_eq_seed, multiply_eq_pairMul]
  have hp := gamma_mul_pos (seed_gamma r) (seed_gamma s)
  constructor
  · rintro ⟨k, hk⟩
    exact rowIndex_eq hp hk
  · intro h
    obtain ⟨k, hk⟩ := rowIndex_spec hp
    refine ⟨k, ?_⟩
    change rowIndex (pairMul (seed r) (seed s)) = t at h
    simpa only [h] using hk

theorem exact_conjecture : OMA.S_oeis_a357097.conjecture := by
  constructor
  · intro x hx
    refine ⟨para x, (source_inRow_iff_para x (para x) hx).mpr rfl, ?_⟩
    intro r hr
    exact ((source_inRow_iff_para x r hx).mp hr).symm
  · intro x y hx hy r s hr hs
    have hxr := (source_inRow_iff_para x r hx).mp hr
    have hys := (source_inRow_iff_para y s hy).mp hs
    have hp : 0 < OMA.S_oeis_a357097.circle x y := by
      rw [source_circle_eq, knuthProduct_eq_circle]
      exact circle_pos hx hy
    refine ⟨hp, ?_⟩
    intro t
    rw [source_inRow_iff_para _ _ hp, product_sameRow_iff]
    have hh : rowProduct r s = para (OMA.S_oeis_a357097.circle x y) := by
      simpa only [source_circle_eq, hxr, hys] using oeis_a357097 x y hx hy
    rw [hh]

end Harvest.Wythoff.LTSAdapter
theorem OMA.solution : type_of% @OMA.S_oeis_a357097.main := Harvest.Wythoff.LTSAdapter.exact_conjecture
