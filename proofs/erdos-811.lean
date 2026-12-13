import OMAStatements.S_erdos_811

namespace OMA.S_erdos_811

namespace Decomp

abbrev C := Fin 6
abbrev Paint (n : ℕ) := Sym2 (Fin n) → C
abbrev PairTable := C → C → ℝ
abbrev Cube := C → C → C → ℝ
abbrev Perm := Equiv.Perm C

def xy (T : Cube) : PairTable := fun i j => ∑ k, T i j k
def xz (T : Cube) : PairTable := fun i k => ∑ j, T i j k
def yz (T : Cube) : PairTable := fun j k => ∑ i, T i j k

def Doubly (P : PairTable) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1)

def Hits (q : ℝ) (P : PairTable) : Prop :=
  ∃ p : Perm, q < P (p 0) (p 1) + P (p 1) (p 0) ∧
    q < P (p 2) (p 3) + P (p 3) (p 2) ∧
    q < P (p 4) (p 5) + P (p 5) (p 4)

def PM := Hits 0

def Edge (P : PairTable) (i j : C) : Prop := i ≠ j ∧ 0 < P i j + P j i

def Compatible (A B D : PairTable) : Prop :=
  ¬ ∃ p : Perm, Edge A (p 0) (p 1) ∧ Edge B (p 2) (p 3) ∧ Edge D (p 4) (p 5)

def Admissible (S : Set PairTable) (T : Cube) : Prop :=
  (∀ i j k, 0 ≤ T i j k) ∧ xy T ∈ S ∧ xz T ∈ S ∧ yz T ∈ S ∧
    Compatible (xy T) (xz T) (yz T)

abbrev Slot := Fin 434

structure Mix where
  w : Slot → ℝ
  t : Slot → Cube

def Fits (S : Set PairTable) (P : PairTable) (m : Mix) : Prop :=
  (∀ l, 0 ≤ m.w l) ∧ (∑ l, m.w l) = 1 ∧
  (∀ l, 0 < m.w l → Admissible S (m.t l) ∧ xy (m.t l) = P) ∧
  (∀ i j k, ∑ l, m.w l * m.t l i j k = P i j / 6)

def pmatrix (p : Perm) : PairTable := fun i j => if p i = j then 1 else 0

-- If all representations force substantial mass onto a finite set of
-- permutation tables, one of them occurs with a duplicate second row.
def Capture (S : Set PairTable) : Prop :=
  ∀ P ∈ S, ∀ D : Finset Perm,
    (∀ m, Fits S P m → ∃ J : Finset Slot, 1 / 2 ≤ ∑ l ∈ J, m.w l ∧
      ∀ l ∈ J, ∃ p ∈ D, xz (m.t l) = pmatrix p) →
    ∃ p ∈ D, pmatrix p ∈ S ∧ ∃ m, Fits S (pmatrix p) m ∧
      ∃ l, 0 < m.w l ∧ yz (m.t l) = pmatrix (Equiv.refl C)

structure Model (S : Set PairTable) : Prop where
  doubly : ∀ P ∈ S, Doubly P
  mix : ∀ P ∈ S, ∃ m, Fits S P m
  capture : Capture S

-- Bit numbers refer to the lexicographic order 01, 02, ..., 45.
def bitIndex (i j : C) : ℕ := i.val * (11 - i.val) / 2 + (j.val - i.val - 1)

def Shape (P : PairTable) (a : ℕ) : Prop :=
  ∃ p : Perm, ∀ i j : C, i < j →
    (Edge P (p i) (p j) ↔ a.testBit (bitIndex i j) = true)

def Inside (P : PairTable) : Prop :=
  ∃ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905] : List ℕ), Shape P a

def Across (P : PairTable) : Prop :=
  ∃ a ∈ ([656,920,1880,1884,2012,4060] : List ℕ), Shape P a

def Small (P : PairTable) : Prop := Shape P 0 ∨ Shape P 36 ∨ Shape P 5905

def Respects (B : Finset C) (P : PairTable) : Prop :=
  ∀ i j, 0 < P i j → ((i ∈ B ↔ j ∈ B) ↔ ¬ PM P)

def Joint (P Q R : PairTable) : Prop :=
  (PM R ↔ ¬ (PM P ↔ PM Q)) ∧
  ((PM P ∨ PM Q ∨ PM R) → ∃ B : Finset C, B.card = 3 ∧
    Respects B P ∧ Respects B Q ∧ Respects B R) ∧
  (Shape P 656 → Shape Q 656 → Small R) ∧
  (Shape P 5905 → Small Q → Small R →
    ∀ i j, Edge Q i j ∨ Edge R i j → Edge P i j)

structure Law (S : Set PairTable) : Prop where
  shapes : ∀ P ∈ S, (PM P ∧ Across P) ∨ (¬ PM P ∧ Inside P)
  split : ∀ P ∈ S, PM P → (∀ i, P i i = 0) ∧
    ∃ B : Finset C, B.card = 3 ∧ Respects B P
  joint : ∀ T, Admissible S T → Joint (xy T) (xz T) (yz T)
  trace : (∀ P ∈ S, ¬ PM P) → ∀ P ∈ S, ¬ Shape P 5905 ∧ 1 ≤ ∑ i, P i i

variable {n : ℕ}

noncomputable def tab (c : Paint n) (x y : Fin n) : PairTable := fun i j =>
  6 * ((Finset.univ.filter fun t => c s(x,t) = i ∧ c s(y,t) = j).card : ℝ) / n

def Opp (c : Paint n) (x y : Fin n) : Prop :=
  x ≠ y ∧ Hits (1 / 1000) (tab c x y)

def Close (e : ℝ) (A P : PairTable) : Prop := ∀ i j, |A i j - P i j| ≤ e

def Approx (e k : ℝ) (A P : PairTable) : Prop :=
  Close e A P ∧ ∀ i j, 0 < P i j → k < A i j

def OnThree (c : Paint n) (S : Set PairTable) (R : PairTable → PairTable → Prop) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z → ∃ T, Admissible S T ∧
    R (tab c x y) (xy T) ∧ R (tab c x z) (xz T) ∧ R (tab c y z) (yz T)

-- Simultaneous pair approximations for four distinct rows. In particular
-- the different triple witnesses must agree exactly on shared pairs.
def OnFour (c : Paint n) (S : Set PairTable) (a k : ℝ) : Prop :=
  ∀ v : Fin 4 → Fin n, Function.Injective v → ∃ D : Fin 4 → Fin 4 → PairTable,
    (∀ i j, i ≠ j → D i j ∈ S ∧ Approx a k (tab c (v i) (v j)) (D i j)) ∧
    ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∃ T, Admissible S T ∧
      xy T = D i j ∧ xz T = D i l ∧ yz T = D j l

structure Near (c : Paint n) (e k : ℝ) (S : Set PairTable) : Prop where
  scales : 0 < k ∧ k ≤ e
  pair : ∀ x y, x ≠ y → ∃ P ∈ S, Approx e k (tab c x y) P
  tri : OnThree c S (Approx e k)
  nested : ∃ r, k ≤ r ∧ r ≤ e ∧ OnThree c S (Approx e r) ∧ OnFour c S r k
  fine : OnThree c S (Close k)
  absent : (∀ x y, ¬ Opp c x y) → ∀ P ∈ S, ¬ Hits (1 / 800) P

def Tiny (e : ℝ) : Prop := 0 < e ∧ e ≤ 1 / 10000000000

def Aligned (c : Paint n) (S : Set PairTable) (e : ℝ) : Prop :=
  ∀ x y, x ≠ y → ∀ P ∈ S, Close e (tab c x y) P → (Opp c x y ↔ PM P)

def Both (s : Fin n → Bool) : Prop := ∃ x y, s x ≠ s y

def Cut (c : Paint n) (s : Fin n → Bool) : Prop :=
  ∀ x y, Opp c x y ↔ s x ≠ s y

abbrev Graphs (n : ℕ) := Fin n → C → Finset C

def otherSize (s : Fin n → Bool) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun y => s x ≠ s y).card

structure Geometry (c : Paint n) (s : Fin n → Bool) (k : ℝ) (H : Graphs n) : Prop where
  simple : ∀ x i, i ∉ H x i
  symm : ∀ x i j, j ∈ H x i ↔ i ∈ H x j
  regular : ∀ x, ∃ d : ℕ, (∀ i, (H x i).card = d) ∧
    |6 * (otherSize s x : ℝ) - d * (n : ℝ)| ≤ (n : ℝ) / 100
  support : ∀ x y, x ≠ y → ∀ i j, k < tab c x y i j →
    (j ∈ H x i ↔ s x ≠ s y)

def Cubic (H : Graphs n) : Prop := ∀ x i, (H x i).card = 3

def Common (c : Paint n) (s : Fin n → Bool) (H : Graphs n) : Prop :=
  ∀ x z, x ≠ z → s x = s z → ∀ i j, 1 / 1000 < tab c x z i j →
    H x i = H z j

def Bip (H : Graphs n) (x : Fin n) (B : Finset C) : Prop :=
  B.card = 3 ∧ ∀ i j, j ∈ H x i ↔ ¬ (i ∈ B ↔ j ∈ B)

-- B is the set of crossing colours. Errors count off-diagonal pairs only.
def Bad (c : Paint n) (s : Fin n → Bool) (B : Finset C) (x y : Fin n) : Prop :=
  x ≠ y ∧ ¬ (c s(x,y) ∈ B ↔ s x ≠ s y)

open scoped Classical in
def Few (c : Paint n) (s : Fin n → Bool) (B : Finset C) (a : ℝ) : Prop :=
  ∀ x, ((Finset.univ.filter fun y => Bad c s B x y).card : ℝ) ≤ a * n

-- A kernel check on the six matching representatives.
-- All edges cross 012 | 345, and one of two displayed matchings occurs.
theorem crossCodes :
    ∀ a ∈ ([656,920,1880,1884,2012,4060] : List ℕ),
      (∀ i j : C, i < j → a.testBit (bitIndex i j) = true → i.val < 3 ∧ 3 ≤ j.val) ∧
      a.testBit (bitIndex 0 5) = true ∧
      ((a.testBit (bitIndex 1 4) = true ∧ a.testBit (bitIndex 2 3) = true) ∨
       (a.testBit (bitIndex 1 3) = true ∧ a.testBit (bitIndex 2 4) = true)) := by
  decide +kernel

theorem insideHole : ∀ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905] : List ℕ),
    a.testBit (bitIndex 4 5) = false := by
  decide +kernel

theorem missing {P : PairTable} (hp : Inside P) :
    ∃ i j, i ≠ j ∧ ¬ Edge P i j := by
  obtain ⟨a, ha, p, hp⟩ := hp
  refine ⟨p 4, p 5, p.injective.ne (by decide), ?_⟩
  rw [hp 4 5 (by decide), insideHole _ ha]
  decide

theorem L1_compress {E : Type} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (hd : Module.finrank ℝ E + 1 ≤ 434) (hn : 0 < n) (f : Fin n → E) :
    ∃ w : Slot → ℝ, ∃ z : Slot → Fin n, (∀ l, 0 ≤ w l) ∧ (∑ l, w l) = 1 ∧
      ∑ l, w l • f (z l) = ∑ i, (1 / (n : ℝ)) • f i := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : (∑ i, (1 / (n : ℝ)) • f i) ∈ convexHull ℝ (Set.range f) := by
    apply (convex_convexHull ℝ _).sum_mem
    · intros; positivity
    · simp [hn'.ne']
    · exact fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
  rw [convexHull_eq_union] at h
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h
  obtain ⟨hsub, ht⟩ := Set.mem_iUnion.mp ht
  obtain ⟨hi, ht⟩ := Set.mem_iUnion.mp ht
  obtain ⟨a, ha, ha1, heq⟩ := Finset.mem_convexHull'.mp ht
  have hcard : Fintype.card ↥t ≤ Fintype.card Slot := by
    rw [Fintype.card_fin]
    exact hi.card_le_finrank_succ.trans ((Nat.add_le_add_right (Submodule.finrank_le _) 1).trans hd)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hh (x : ↥t) : ∃ i, f i = x.val := hsub x.property
  choose g hg using hh
  let w := Function.extend e (fun x => a x.val) (fun _ => 0)
  let z := Function.extend e g (fun _ => (⟨0, hn⟩ : Fin n))
  have hw (x : ↥t) : w (e x) = a x.val := e.injective.extend_apply _ _ _
  have hz (x : ↥t) : z (e x) = g x := e.injective.extend_apply _ _ _
  have hw0 (l : Slot) (hl : l ∉ Set.range e) : w l = 0 :=
    Function.extend_apply' _ _ _ hl
  refine ⟨w, z, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hl
      rw [hw]
      exact ha _ x.property
    exact (hw0 l hl).ge
  · rw [← ha1, Finset.sum_subtype t (p := fun x => x ∈ t) (fun _ => Iff.rfl)]
    exact (Fintype.sum_of_injective e e.injective _ w hw0 fun x => (hw x).symm).symm
  · rw [← heq, Finset.sum_subtype t (p := fun x => x ∈ t) (fun _ => Iff.rfl)]
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro l hl
      rw [hw0 l hl, zero_smul]
    intro x
    rw [hw, hz, hg]

theorem L1_tagged (hn : 0 < n) (T : Fin n → Cube) (A B : Finset (Fin n)) :
    ∃ w : Slot → ℝ, ∃ z : Slot → Fin n, (∀ l, 0 ≤ w l) ∧ (∑ l, w l) = 1 ∧
      (∀ i j k, ∑ l, w l * T (z l) i j k = ∑ v, (1 / (n : ℝ)) * T v i j k) ∧
      (∑ l, if z l ∈ A then w l else 0) = (A.card : ℝ) / n ∧
      (∑ l, if z l ∈ B then w l else 0) = (B.card : ℝ) / n := by
  let f (v : Fin n) : Cube × ℝ × ℝ :=
    (T v, if v ∈ A then 1 else 0, if v ∈ B then 1 else 0)
  have hd : Module.finrank ℝ (Cube × ℝ × ℝ) + 1 ≤ 434 := by
    simp [Module.finrank_prod, Cube, C, Module.finrank_pi_fintype, Module.finrank_self]
  obtain ⟨w, z, hw, hw1, he⟩ := L1_compress hd hn f
  refine ⟨w, z, hw, hw1, ?_, ?_, ?_⟩
  · intro i j k
    have hh := congrArg (fun u : Cube × ℝ × ℝ => u.1 i j k) he
    simpa only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f] using hh
  · have hh := congrArg (fun u : Cube × ℝ × ℝ => u.2.1) he
    simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, f,
      mul_ite, mul_one, mul_zero] at hh
    rw [hh, ← Finset.sum_filter]
    simp [div_eq_mul_inv]
  · have hh := congrArg (fun u : Cube × ℝ × ℝ => u.2.2) he
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, f, mul_ite, mul_one, mul_zero] at hh
    rw [hh, ← Finset.sum_filter]
    simp [div_eq_mul_inv]

theorem L1_row {c : Paint n} (hn : 0 < n) (hr : n % 6 = 1) (hb : Balanced c)
    (x : Fin n) (i : C) :
    1 - 6 / (n : ℝ) ≤ 6 / (n : ℝ) * (∑ t, if c s(x,t) = i then (1 : ℝ) else 0) ∧
    6 / (n : ℝ) * (∑ t, if c s(x,t) = i then (1 : ℝ) else 0) ≤ 1 + 6 / (n : ℝ) := by
  rw [Finset.sum_boole]
  let A := Finset.univ.filter fun t => t ≠ x ∧ c s(x,t) = i
  let B := Finset.univ.filter fun t => c s(x,t) = i
  have ha : A.card = n / 6 := hb x i
  have h₁ : A.card ≤ B.card := Finset.card_le_card (by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩)
  have h₂ : B.card ≤ A.card + 1 := by
    refine (Finset.card_le_card (t := insert x A) ?_).trans (Finset.card_insert_le _ _)
    intro t ht
    by_cases h : t = x
    · simp [h]
    exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp ht).2⟩))
  have hh : n ≤ 6 * B.card + 6 := by omega
  have hh' : 6 * B.card ≤ n + 6 := by omega
  have h₃ : (n : ℝ) ≤ 6 * (B.card : ℝ) + 6 := by exact_mod_cast hh
  have h₄ : 6 * (B.card : ℝ) ≤ (n : ℝ) + 6 := by exact_mod_cast hh'
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  change 1 - 6 / (n : ℝ) ≤ 6 / (n : ℝ) * B.card ∧ 6 / (n : ℝ) * B.card ≤ 1 + 6 / (n : ℝ)
  constructor <;> field_simp <;> linarith

theorem L1_tab (c : Paint n) (x y : Fin n) (i j : C) :
    tab c x y i j = 6 / (n : ℝ) *
      ∑ t, if c s(x,t) = i ∧ c s(y,t) = j then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]
  unfold tab
  ring

theorem L1_margins {c : Paint n} (hn : 0 < n) (hr : n % 6 = 1) (hb : Balanced c)
    (x y : Fin n) (i : C) :
    (1 - 6 / (n : ℝ) ≤ ∑ j, tab c x y i j ∧ ∑ j, tab c x y i j ≤ 1 + 6 / (n : ℝ)) ∧
    (1 - 6 / (n : ℝ) ≤ ∑ j, tab c x y j i ∧ ∑ j, tab c x y j i ≤ 1 + 6 / (n : ℝ)) := by
  constructor
  · simp_rw [L1_tab]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h (t : Fin n) : (∑ j : C, if c s(x,t) = i ∧ c s(y,t) = j then (1 : ℝ) else 0) =
        if c s(x,t) = i then 1 else 0 := by
      by_cases he : c s(x,t) = i <;> simp [he]
    simp_rw [h]
    exact L1_row hn hr hb x i
  · simp_rw [L1_tab]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h (t : Fin n) : (∑ j : C, if c s(x,t) = j ∧ c s(y,t) = i then (1 : ℝ) else 0) =
        if c s(y,t) = i then 1 else 0 := by
      by_cases he : c s(y,t) = i <;> simp [he]
    simp_rw [h]
    exact L1_row hn hr hb y i

theorem L1_bounds (hn : 0 < n) (p : Fin n → Prop) [DecidablePred p] :
    0 ≤ 6 / (n : ℝ) * (∑ t, if p t then (1 : ℝ) else 0) ∧
    6 / (n : ℝ) * (∑ t, if p t then (1 : ℝ) else 0) ≤ 6 := by
  rw [Finset.sum_boole, div_mul_eq_mul_div]
  have h : (Finset.univ.filter p).card ≤ n := by simpa using Finset.card_le_univ (Finset.univ.filter p)
  exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num))⟩

set_option maxHeartbeats 1000000 in
theorem L1_observe {c : Paint n} (hn : 0 < n) (hr : n % 6 = 1) (hb : Balanced c)
    (x y : Fin n) : ∃ T : Fin n → Cube,
      (∀ z i j k, 0 ≤ T z i j k ∧ T z i j k ≤ 6) ∧
      (∀ z, xy (T z) = tab c x y ∧ xz (T z) = tab c x z ∧ yz (T z) = tab c y z) ∧
      (∀ i j k, tab c x y i j / 6 * (1 - 6 / (n : ℝ)) ≤
        (∑ z, (1 / (n : ℝ)) * T z i j k) ∧
        (∑ z, (1 / (n : ℝ)) * T z i j k) ≤ tab c x y i j / 6 * (1 + 6 / (n : ℝ))) := by
  let T (z : Fin n) : Cube := fun i j k => 6 / (n : ℝ) *
    ∑ t, if c s(x,t) = i ∧ c s(y,t) = j ∧ c s(z,t) = k then (1 : ℝ) else 0
  refine ⟨T, fun z i j k => L1_bounds hn (fun t =>
    c s(x,t) = i ∧ c s(y,t) = j ∧ c s(z,t) = k), ?_, ?_⟩
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · funext i j
      unfold xy T
      rw [L1_tab, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : c s(x,t) = i <;> by_cases g : c s(y,t) = j <;> simp [h,g]
    · funext i k
      unfold xz T
      rw [L1_tab, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : c s(x,t) = i <;> by_cases g : c s(z,t) = k <;> simp [h,g]
    · funext j k
      unfold yz T
      rw [L1_tab, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : c s(y,t) = j <;> by_cases g : c s(z,t) = k <;> simp [h,g]
  intro i j k
  let a (t : Fin n) : ℝ := if c s(x,t) = i ∧ c s(y,t) = j then 1 else 0
  let b (t z : Fin n) : ℝ := if c s(t,z) = k then 1 else 0
  have ht (z : Fin n) : T z i j k = 6 / (n : ℝ) * ∑ t, a t * b t z := by
    unfold T
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [show s(z,t) = s(t,z) from Sym2.eq_swap]
    unfold a b
    by_cases h : c s(x,t) = i <;> by_cases g : c s(y,t) = j <;> simp [h,g]
  have hmean : (∑ z, (1 / (n : ℝ)) * T z i j k) =
      1 / (n : ℝ) * ∑ t, a t * (6 / (n : ℝ) * ∑ z, b t z) := by
    simp_rw [ht]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.mul_sum]
    ring
  have ha : tab c x y i j / 6 = 1 / (n : ℝ) * ∑ t, a t := by
    rw [L1_tab]
    unfold a
    ring
  rw [hmean, ha, mul_assoc, mul_assoc, Finset.sum_mul, Finset.sum_mul]
  have hn' : 0 ≤ 1 / (n : ℝ) := by positivity
  have hp (t : Fin n) : 0 ≤ a t := by unfold a; split <;> norm_num
  exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (L1_row hn hr hb t k).1 (hp t)) hn',
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (L1_row hn hr hb t k).2 (hp t)) hn'⟩

theorem L1_six {α : Type} {a b c d e f : α}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (af : a ≠ f)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (bf : b ≠ f)
    (cd : c ≠ d) (ce : c ≠ e) (cf : c ≠ f)
    (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f) :
    Function.Injective ![a,b,c,d,e,f] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

theorem L1_bridge {c : Paint n} (x y : Fin n) (i j : C) (B : Finset (Fin n))
    (hb : B.card ≤ 5) (he : 60 / (n : ℝ) < tab c x y i j + tab c x y j i) :
    ∃ t ∉ B, (c s(x,t) = i ∧ c s(t,y) = j) ∨ (c s(x,t) = j ∧ c s(t,y) = i) := by
  have aux (a b : C) (h : 30 / (n : ℝ) < tab c x y a b) :
      ∃ t ∉ B, c s(x,t) = a ∧ c s(t,y) = b := by
    let A := Finset.univ.filter fun t => c s(x,t) = a ∧ c s(y,t) = b
    have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from by have := x.isLt; omega)
    have ha : B.card < A.card := by
      by_contra! hle
      have hle' : (A.card : ℝ) ≤ 5 := by exact_mod_cast hle.trans hb
      change 30 / (n : ℝ) < 6 * (A.card : ℝ) / n at h
      field_simp at h
      linarith
    obtain ⟨t, ht, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card ha
    refine ⟨t, hn, ?_⟩
    rw [show s(t,y) = s(y,t) from Sym2.eq_swap]
    exact (Finset.mem_filter.mp ht).2
  by_cases h : 30 / (n : ℝ) < tab c x y i j
  · obtain ⟨t, ht, e⟩ := aux i j h
    exact ⟨t, ht, Or.inl e⟩
  have h' : 30 / (n : ℝ) < tab c x y j i := by
    have eq : 60 / (n : ℝ) = 30 / (n : ℝ) + 30 / n := by ring
    linarith
  obtain ⟨t, ht, e⟩ := aux j i h'
  exact ⟨t, ht, Or.inr e⟩

set_option maxHeartbeats 1500000 in
theorem L1_cycle {c : Paint n} {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p : Perm)
    (a : 60 / (n : ℝ) < tab c x y (p 0) (p 1) + tab c x y (p 1) (p 0))
    (b : 60 / (n : ℝ) < tab c x z (p 2) (p 3) + tab c x z (p 3) (p 2))
    (d : 60 / (n : ℝ) < tab c y z (p 4) (p 5) + tab c y z (p 5) (p 4)) :
    ∃ f, RainbowC6 c f := by
  have h3 : ({x,y,z} : Finset (Fin n)).card ≤ 3 := by
    have := Finset.card_insert_le x ({y,z} : Finset (Fin n))
    have := Finset.card_insert_le y ({z} : Finset (Fin n))
    have := Finset.card_singleton z
    omega
  obtain ⟨u, hu, eu⟩ := L1_bridge x y _ _ {x,y,z} (by omega) a
  have h4 : ({u,x,y,z} : Finset (Fin n)).card ≤ 4 := by
    have := Finset.card_insert_le u ({x,y,z} : Finset (Fin n))
    omega
  obtain ⟨v, hv, ev⟩ := L1_bridge x z _ _ {u,x,y,z} (by omega) b
  have h5 : ({v,u,x,y,z} : Finset (Fin n)).card ≤ 5 := by
    have := Finset.card_insert_le v ({u,x,y,z} : Finset (Fin n))
    omega
  obtain ⟨w, hw, ew⟩ := L1_bridge y z _ _ {v,u,x,y,z} h5 d
  let f : C → Fin n := ![x,u,y,w,z,v]
  refine ⟨f, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu hv hw
    unfold f
    apply L1_six <;> grind
  have hh : (fun i : C => c s(f i, f (i+1))) =
      ![c s(x,u),c s(u,y),c s(y,w),c s(w,z),c s(v,z),c s(x,v)] := by
    funext i
    fin_cases i <;> first | rfl | exact congrArg c Sym2.eq_swap
  rw [hh]
  rcases eu with ⟨hu1,hu2⟩ | ⟨hu1,hu2⟩ <;>
    rcases ev with ⟨hv1,hv2⟩ | ⟨hv1,hv2⟩ <;>
    rcases ew with ⟨hw1,hw2⟩ | ⟨hw1,hw2⟩ <;>
    rw [hu1,hu2,hv1,hv2,hw1,hw2] <;>
    apply L1_six <;> exact p.injective.ne (by decide)

open Filter Topology in
theorem L1_limit (U : Ultrafilter ℕ) (f : ℕ → ℝ) (h : ∀ t, 0 ≤ f t ∧ f t ≤ 6) :
    ∃ r, Tendsto f (U : Filter ℕ) (𝓝 r) ∧ 0 ≤ r := by
  have hh : (↑(Ultrafilter.map f U) : Filter ℝ) ≤ 𝓟 (Set.Icc (0 : ℝ) 6) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact Eventually.of_forall h
  obtain ⟨r, hr, hr'⟩ := isCompact_Icc.ultrafilter_le_nhds _ hh
  rw [Ultrafilter.coe_map] at hr'
  exact ⟨r, hr', hr.1⟩

open Filter Topology in
theorem L1_squeeze {U : Ultrafilter ℕ} {N : ℕ → ℕ}
    (hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop)
    {f : ℕ → ℝ} (h : ∀ t, 1 - 6 / (N t : ℝ) ≤ f t ∧ f t ≤ 1 + 6 / (N t : ℝ)) :
    Tendsto f (U : Filter ℕ) (𝓝 1) := by
  have ht : Tendsto (fun t => 6 / (N t : ℝ)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  have hu := (tendsto_const_nhds (x := (1 : ℝ))).add ht
  simp only [sub_zero, add_zero] at hl hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (Eventually.of_forall fun t => (h t).1) (Eventually.of_forall fun t => (h t).2)

open Filter Topology in
theorem L1_pairs (U : Ultrafilter ℕ) {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    (hn : ∀ t, 0 < N t) (hr : ∀ t, N t % 6 = 1) (hb : ∀ t, Balanced (c t))
    (hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop)
    (x y : ∀ t, Fin (N t)) :
    ∃ P : PairTable, Doubly P ∧ ∀ i j,
      Tendsto (fun t => tab (c t) (x t) (y t) i j) (U : Filter ℕ) (𝓝 (P i j)) := by
  have b (i j : C) (t : ℕ) : 0 ≤ tab (c t) (x t) (y t) i j ∧
      tab (c t) (x t) (y t) i j ≤ 6 := by
    rw [L1_tab]
    exact L1_bounds (hn t) _
  choose P hp hnn using fun i j => L1_limit U _ (b i j)
  refine ⟨P, ⟨hnn, ?_, ?_⟩, hp⟩
  · intro i
    exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun j _ => hp i j))
      (L1_squeeze hN fun t => (L1_margins (hn t) (hr t) (hb t) (x t) (y t) i).1)
  intro i
  exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun j _ => hp j i))
    (L1_squeeze hN fun t => (L1_margins (hn t) (hr t) (hb t) (x t) (y t) i).2)

open Filter Topology in
theorem L1_compatible {U : Ultrafilter ℕ} {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    (hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop)
    (hno : ∀ t, ¬ ∃ f, RainbowC6 (c t) f)
    {P : (∀ t, Fin (N t)) → (∀ t, Fin (N t)) → PairTable}
    (hp : ∀ x y i j, Tendsto (fun t => tab (c t) (x t) (y t) i j)
      (U : Filter ℕ) (𝓝 (P x y i j)))
    (x y z : ∀ t, Fin (N t))
    (hd : ∀ᶠ t in (U : Filter ℕ), x t ≠ y t ∧ x t ≠ z t ∧ y t ≠ z t) :
    Compatible (P x y) (P x z) (P y z) := by
  rintro ⟨p, ha, hb, hd'⟩
  have ht : Tendsto (fun t => 60 / (N t : ℝ)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have aa := ht.eventually_lt ((hp x y (p 0) (p 1)).add (hp x y (p 1) (p 0))) ha.2
  have bb := ht.eventually_lt ((hp x z (p 2) (p 3)).add (hp x z (p 3) (p 2))) hb.2
  have dd := ht.eventually_lt ((hp y z (p 4) (p 5)).add (hp y z (p 5) (p 4))) hd'.2
  obtain ⟨t, ⟨h1,h2,h3⟩, a, b, d⟩ := (hd.and (aa.and (bb.and dd))).exists
  exact hno t (L1_cycle h1 h2 h3 p a b d)

open Filter Topology in
theorem L1_triple {U : Ultrafilter ℕ} {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    {P : (∀ t, Fin (N t)) → (∀ t, Fin (N t)) → PairTable}
    (hp : ∀ x y i j, Tendsto (fun t => tab (c t) (x t) (y t) i j)
      (U : Filter ℕ) (𝓝 (P x y i j)))
    (x y z : ∀ t, Fin (N t))
    (R : ℕ → Cube) (hb : ∀ t i j k, 0 ≤ R t i j k ∧ R t i j k ≤ 6)
    (hr : ∀ t, xy (R t) = tab (c t) (x t) (y t) ∧ xz (R t) = tab (c t) (x t) (z t) ∧
      yz (R t) = tab (c t) (y t) (z t)) :
    ∃ T : Cube, (∀ i j k, Tendsto (fun t => R t i j k) (U : Filter ℕ) (𝓝 (T i j k))) ∧
      (∀ i j k, 0 ≤ T i j k) ∧ xy T = P x y ∧ xz T = P x z ∧ yz T = P y z := by
  choose T ht hnn using fun i j k => L1_limit U _ (fun t => hb t i j k)
  refine ⟨T, ht, hnn, ?_, ?_, ?_⟩
  · funext i j
    apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun k _ => ht i j k))
    exact (hp x y i j).congr' (Eventually.of_forall fun t =>
      congrFun (congrFun (hr t).1.symm i) j)
  · funext i k
    apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun j _ => ht i j k))
    exact (hp x z i k).congr' (Eventually.of_forall fun t =>
      congrFun (congrFun (hr t).2.1.symm i) k)
  funext j k
  apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun i _ => ht i j k))
  exact (hp y z j k).congr' (Eventually.of_forall fun t =>
    congrFun (congrFun (hr t).2.2.symm j) k)

open Filter Topology in
open scoped Classical in
theorem L1_tagLimit {U : Ultrafilter ℕ} {N : ℕ → ℕ} {w : ℕ → Slot → ℝ}
    {a : Slot → ℝ} (ha : ∀ l, Tendsto (fun t => w t l) (U : Filter ℕ) (𝓝 (a l)))
    (z : Slot → ∀ t, Fin (N t)) (A : ∀ t, Finset (Fin (N t)))
    (he : ∀ t, (∑ l, if z l t ∈ A t then w t l else 0) = ((A t).card : ℝ) / N t) :
    Tendsto (fun t => ((A t).card : ℝ) / N t) (U : Filter ℕ)
      (𝓝 (∑ l, if ∀ᶠ t in (U : Filter ℕ), z l t ∈ A t then a l else 0)) := by
  have h (l : Slot) : Tendsto (fun t => if z l t ∈ A t then w t l else 0) (U : Filter ℕ)
      (𝓝 (if ∀ᶠ t in (U : Filter ℕ), z l t ∈ A t then a l else 0)) := by
    split
    next hh => exact (ha l).congr' (hh.mono fun _ hm => (if_pos hm).symm)
    next hh =>
      have hn := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hh)
      exact tendsto_const_nhds.congr' (hn.mono fun _ hm => (if_neg hm).symm)
  exact (tendsto_finsetSum Finset.univ fun l _ => h l).congr' (Eventually.of_forall he)

open Filter Topology in
theorem L1_mean {U : Ultrafilter ℕ} {N : ℕ → ℕ}
    (hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop)
    {p f : ℕ → ℝ} {q : ℝ} (hp : Tendsto p (U : Filter ℕ) (𝓝 q))
    (h : ∀ t, p t / 6 * (1 - 6 / (N t : ℝ)) ≤ f t ∧
              f t ≤ p t / 6 * (1 + 6 / (N t : ℝ))) :
    Tendsto f (U : Filter ℕ) (𝓝 (q / 6)) := by
  have ht : Tendsto (fun t => 6 / (N t : ℝ)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hl := (hp.div_const 6).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub ht)
  have hu := (hp.div_const 6).mul ((tendsto_const_nhds (x := (1 : ℝ))).add ht)
  simp only [sub_zero, add_zero, mul_one] at hl hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (Eventually.of_forall fun t => (h t).1) (Eventually.of_forall fun t => (h t).2)

open Filter Topology in
open scoped Classical in
set_option maxHeartbeats 1200000 in
theorem L1_mix {U : Ultrafilter ℕ} {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    (hn : ∀ t, 0 < N t) (hr : ∀ t, N t % 6 = 1) (hb : ∀ t, Balanced (c t))
    (hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop)
    {P : (∀ t, Fin (N t)) → (∀ t, Fin (N t)) → PairTable}
    (hp : ∀ x y i j, Tendsto (fun t => tab (c t) (x t) (y t) i j)
      (U : Filter ℕ) (𝓝 (P x y i j)))
    {S : Set PairTable}
    (good : ∀ x y z : ∀ t, Fin (N t), (∀ᶠ t in (U : Filter ℕ), x t ≠ y t ∧ x t ≠ z t ∧ y t ≠ z t) →
      ∀ T : Cube, (∀ i j k, 0 ≤ T i j k) → xy T = P x y → xz T = P x z → yz T = P y z →
        Admissible S T)
    (x y : ∀ t, Fin (N t)) (hd : ∀ᶠ t in (U : Filter ℕ), x t ≠ y t)
    (A : ∀ t, Finset (Fin (N t))) :
    ∃ m, Fits S (P x y) m ∧ ∃ z : Slot → ∀ t, Fin (N t),
      (∀ l, xz (m.t l) = P x (z l)) ∧
      (∀ l, 0 < m.w l → ∀ᶠ t in (U : Filter ℕ), x t ≠ z l t) ∧
      Tendsto (fun t => ((A t).card : ℝ) / N t) (U : Filter ℕ)
        (𝓝 (∑ l, if ∀ᶠ t in (U : Filter ℕ), z l t ∈ A t then m.w l else 0)) := by
  choose R rb rp rm using fun t => L1_observe (hn t) (hr t) (hb t) (x t) (y t)
  let B (t : ℕ) : Finset (Fin (N t)) := {x t, y t}
  choose w v hw hw1 he ha hb' using fun t => L1_tagged (hn t) (R t) (A t) (B t)
  let z (l : Slot) (t : ℕ) := v t l
  have bw (l : Slot) (t : ℕ) : 0 ≤ w t l ∧ w t l ≤ 6 := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := w t)
      (fun i _ => hw t i) (Finset.mem_univ l)
    rw [hw1] at h
    exact ⟨hw t l, h.trans (by norm_num)⟩
  choose a hlim hpos using fun l => L1_limit U _ (bw l)
  choose T ht hnn hxy hxz hyz using fun l =>
    L1_triple hp x y (z l) (fun t => R t (z l t))
      (fun t => rb t (z l t)) (fun t => rp t (z l t))
  have hb0 := L1_tagLimit hlim z B hb'
  have bz : (∑ l, if ∀ᶠ t in (U : Filter ℕ), z l t ∈ B t then a l else 0) = 0 := by
    have hh : Tendsto (fun t => 2 / (N t : ℝ)) (U : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    apply tendsto_nhds_unique hb0
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · exact Eventually.of_forall fun t => by positivity
    refine Eventually.of_forall fun t => ?_
    have hc : (B t).card ≤ 2 := by
      have := Finset.card_insert_le (x t) ({y t} : Finset (Fin (N t)))
      simp only [Finset.card_singleton] at this
      exact this
    have hc' : ((B t).card : ℝ) ≤ 2 := by exact_mod_cast hc
    have hnr : 0 < (N t : ℝ) := by exact_mod_cast hn t
    field_simp
    exact hc'
  have hv (l : Slot) (hl : 0 < a l) :
      ∀ᶠ t in (U : Filter ℕ), x t ≠ y t ∧ x t ≠ z l t ∧ y t ≠ z l t := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
      split <;> first | exact hpos i | exact le_rfl)).mp bz l (Finset.mem_univ l)
    have hnmem : ¬ ∀ᶠ t in (U : Filter ℕ), z l t ∈ B t := by
      intro hh
      rw [if_pos hh] at hz
      exact hl.ne' hz
    have hnm := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hnmem)
    filter_upwards [hd, hnm] with t h h'
    simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at h'
    exact ⟨h, Ne.symm h'.1, Ne.symm h'.2⟩
  refine ⟨⟨a,T⟩, ⟨hpos, ?_, ?_, ?_⟩, z, hxz, fun l hl => (hv l hl).mono (fun _ h => h.2.1), L1_tagLimit hlim z A ha⟩
  · exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun l _ => hlim l))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun t => (hw1 t).symm))
  · exact fun l hl => ⟨good x y (z l) (hv l hl) (T l) (hnn l) (hxy l) (hxz l) (hyz l), hxy l⟩
  intro i j k
  apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ
    (fun l _ => (hlim l).mul (ht l i j k)))
  exact (L1_mean hN (hp x y i j) (fun t => rm t i j k)).congr'
    (Eventually.of_forall fun t => (he t i j k).symm)

theorem L1_top {α : Type} [DecidableEq α] (f : α → ℝ) (s : Finset α)
    (m : ℕ) (hm : m ≤ s.card) :
    ∃ A : Finset α, A ⊆ s ∧ A.card = m ∧ ∀ i ∈ A, ∀ j ∈ s, j ∉ A → f j ≤ f i := by
  induction m generalizing s with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image f (Finset.card_pos.mp (by omega))
    obtain ⟨A, hs, he, ht⟩ := ih (s.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
    have hni : i ∉ A := fun h => (Finset.mem_erase.mp (hs h)).1 rfl
    refine ⟨insert i A, ?_, by rw [Finset.card_insert_of_notMem hni, he], ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact hi
      exact (Finset.mem_erase.mp (hs h)).2
    intro x hx j hj hj'
    rw [Finset.mem_insert, not_or] at hj'
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hmax j hj
    exact ht x h j (Finset.mem_erase.mpr ⟨hj'.1,hj⟩) hj'.2

theorem L1_score {P : PairTable} (h : Doubly P) (p : Perm)
    (hs : 6 ≤ ∑ i, P i (p i)) : P = pmatrix p := by
  have le (i : C) : P i (p i) ≤ 1 := by
    rw [← h.2.1 i]
    exact Finset.single_le_sum (fun j _ => h.1 i j) (Finset.mem_univ _)
  have eq : ∑ i, (1 - P i (p i)) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun i _ => by linarith [le i])
    rw [Finset.sum_sub_distrib]
    have h6 : (∑ _i : C, (1 : ℝ)) = 6 := by simp [C]
    linarith
  have hi (i : C) : P i (p i) = 1 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (f := fun i => 1 - P i (p i))
      (fun j _ => by linarith [le j])).mp eq i (Finset.mem_univ _)
    linarith
  funext i j
  unfold pmatrix
  split
  next hh => rw [← hh, hi]
  next hh =>
    have hz : ∑ t ∈ Finset.univ.erase (p i), P i t = 0 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), h.2.1, hi, sub_self]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => h.1 i t)).mp hz j
      (Finset.mem_erase.mpr ⟨Ne.symm hh, Finset.mem_univ _⟩)

theorem L1_duplicate {T : Cube} (hn : ∀ i j k, 0 ≤ T i j k) (h : Doubly (yz T))
    (p : Perm) (ha : xy T = pmatrix p) (hb : xz T = pmatrix p) :
    yz T = pmatrix (Equiv.refl C) := by
  have off (j k : C) (hk : j ≠ k) : yz T j k = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : p i = j
    · have he : ∑ b, T i b k = 0 := by
        change xz T i k = 0
        rw [hb, pmatrix, if_neg (show p i ≠ k by rwa [hi])]
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hn i b k)).mp he j (Finset.mem_univ _)
    have he : ∑ b, T i j b = 0 := by
      change xy T i j = 0
      rw [ha, pmatrix, if_neg hi]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hn i j b)).mp he k (Finset.mem_univ _)
  funext j k
  by_cases hne : j = k
  · subst k
    rw [pmatrix, if_pos (show (Equiv.refl C) j = j from rfl), ← h.2.1 j, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      (fun b _ hb' => off j b hb'.symm)]
  rw [pmatrix, if_neg (show (Equiv.refl C) j ≠ k from hne), off j k hne]

theorem L1_outside (a : Slot → ℝ) (ha : ∀ l, 0 ≤ a l) (R : Slot → Prop)
    [DecidablePred R] (J : Finset Slot) (hj : 1 / 2 ≤ ∑ l ∈ J, a l)
    (hr : (∑ l, if R l then a l else 0) ≤ 1 / 4) :
    ∃ l ∈ J, 0 < a l ∧ ¬ R l := by
  by_contra h
  have he : (∑ l ∈ J, a l) ≤ ∑ l, if R l then a l else 0 := by
    calc
      _ ≤ ∑ l ∈ J, if R l then a l else 0 := by
        apply Finset.sum_le_sum
        intro l hl
        split
        · exact le_rfl
        next hn => exact le_of_not_gt fun hp => h ⟨l,hl,hp,hn⟩
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun l _ _ => by split <;> first | exact ha l | exact le_rfl)
  linarith

theorem L1_inside (a : Slot → ℝ) (R : Slot → Prop) [DecidablePred R]
    (hr : 0 < ∑ l, if R l then a l else 0) :
    ∃ l, 0 < a l ∧ R l := by
  by_contra h
  have hh : (∑ l, if R l then a l else 0) ≤ ∑ _l : Slot, (0 : ℝ) := by
    apply Finset.sum_le_sum
    intro l _
    split
    next h' => exact le_of_not_gt fun hp => h ⟨l,hp,h'⟩
    exact le_rfl
  simp only [Finset.sum_const_zero] at hh
  exact hr.not_ge hh

open Filter Topology in
theorem L1_fraction {U : Ultrafilter ℕ} {N : ℕ → ℕ}
    (hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop)
    {M : ℕ} (hm : 0 < M) {r : ℝ}
    (h : Tendsto (fun t => ((N t / M : ℕ) : ℝ) / N t) (U : Filter ℕ) (𝓝 r)) :
    0 < r := by
  have hm' : 0 < (M : ℝ) := by exact_mod_cast hm
  apply lt_of_lt_of_le (by positivity : 0 < 1 / (2 * (M : ℝ)))
  apply ge_of_tendsto h
  filter_upwards [hN.eventually (eventually_ge_atTop (2 * (M : ℝ)))] with t ht
  have hn' : 0 < (N t : ℝ) := by linarith
  have he : (N t : ℝ) < ((N t / M : ℕ) : ℝ) * M + M := by
    exact_mod_cast (Nat.lt_div_mul_add (a := N t) hm)
  field_simp
  linarith

open Filter Topology in
open scoped Classical in
set_option maxHeartbeats 1500000 in
theorem L1_capture {U : Ultrafilter ℕ} {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    (hn : ∀ t, 0 < N t) (hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop)
    {P : (∀ t, Fin (N t)) → (∀ t, Fin (N t)) → PairTable}
    (hp : ∀ x y i j, Tendsto (fun t => tab (c t) (x t) (y t) i j)
      (U : Filter ℕ) (𝓝 (P x y i j)))
    {S : Set PairTable} (hs : ∀ Q ∈ S, Doubly Q)
    (rep : ∀ Q ∈ S, ∃ x y : ∀ t, Fin (N t), (∀ᶠ t in (U : Filter ℕ), x t ≠ y t) ∧ Q = P x y)
    (mix : ∀ (x y : ∀ t, Fin (N t)), (∀ᶠ t in (U : Filter ℕ), x t ≠ y t) →
      ∀ A : ∀ t, Finset (Fin (N t)), ∃ m, Fits S (P x y) m ∧ ∃ z : Slot → ∀ t, Fin (N t),
        (∀ l, xz (m.t l) = P x (z l)) ∧
        (∀ l, 0 < m.w l → ∀ᶠ t in (U : Filter ℕ), x t ≠ z l t) ∧
        Tendsto (fun t => ((A t).card : ℝ) / N t) (U : Filter ℕ)
          (𝓝 (∑ l, if ∀ᶠ t in (U : Filter ℕ), z l t ∈ A t then m.w l else 0))) :
    Capture S := by
  intro Q hQ D force
  obtain ⟨x, y, hd, rfl⟩ := rep Q hQ
  let M := 4 * (D.card + 1)
  have hm : 0 < M := by unfold M; omega
  let score (t : ℕ) (p : Perm) (v : Fin (N t)) := ∑ i, tab (c t) (x t) v i (p i)
  have le (t : ℕ) : N t / M ≤ (Finset.univ : Finset (Fin (N t))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h := Nat.div_mul_le_self (N t) M
    have h' := Nat.mul_le_mul_left (N t / M) (show 1 ≤ M by omega)
    simpa using h'.trans h
  choose A hsub ha top using fun (t : ℕ) (p : Perm) => L1_top (score t p) _ _ (le t)
  let B (t : ℕ) := D.biUnion (A t)
  have small (t : ℕ) : ((B t).card : ℝ) / N t ≤ 1 / 4 := by
    have hc : (B t).card ≤ D.card * (N t / M) := by
      apply Finset.card_biUnion_le.trans
      simp [ha]
    have hh : (B t).card * 4 ≤ N t := by
      calc
        _ ≤ D.card * (N t / M) * 4 := Nat.mul_le_mul_right _ hc
        _ = N t / M * (4 * D.card) := by ring
        _ ≤ N t / M * M := Nat.mul_le_mul_left _ (by unfold M; omega)
        _ ≤ N t := Nat.div_mul_le_self _ _
    have hh' : ((B t).card : ℝ) * 4 ≤ N t := by exact_mod_cast hh
    have hnr : 0 < (N t : ℝ) := by exact_mod_cast hn t
    field_simp
    linarith
  obtain ⟨m, hf, z, he, hdif, hb⟩ := mix x y hd B
  obtain ⟨J, hj, hit⟩ := force m hf
  obtain ⟨l, hl, hpos, hout⟩ := L1_outside m.w hf.1
    (fun l => ∀ᶠ t in (U : Filter ℕ), z l t ∈ B t) J hj
    (le_of_tendsto hb (Eventually.of_forall small))
  obtain ⟨p, hpd, hpi⟩ := hit l hl
  have hpz := (he l).symm.trans hpi
  have hps : pmatrix p ∈ S := hpi ▸ (hf.2.2.1 l hpos).1.2.2.1
  have hdz := hdif l hpos
  obtain ⟨u, hu, v, hv, -, hfrac⟩ := mix x (z l) hdz (fun t => A t p)
  simp only [ha] at hfrac
  obtain ⟨r, hr, hin⟩ := L1_inside u.w (fun r => ∀ᶠ t in (U : Filter ℕ), v r t ∈ A t p)
    (L1_fraction hN hm hfrac)
  have hout' := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hout)
  have st (b : ∀ t, Fin (N t)) : Tendsto (fun t => score t p (b t)) (U : Filter ℕ)
      (𝓝 (∑ i, P x b i (p i))) :=
    tendsto_finsetSum Finset.univ fun i _ => hp x b i (p i)
  have hsix : 6 ≤ ∑ i, P x (v r) i (p i) := by
    have he' : (∑ i, P x (z l) i (p i)) = 6 := by simp [hpz, pmatrix, C]
    rw [← he']
    apply le_of_tendsto_of_tendsto (st (z l)) (st (v r))
    filter_upwards [hin, hout'] with t ht ht'
    exact top t p _ ht _ (Finset.mem_univ _) fun h =>
      ht' (Finset.mem_biUnion.mpr ⟨p, hpd, h⟩)
  have ha' := (hu.2.2.1 r hr).1
  have hquad : Doubly (P x (v r)) := by rw [← hv r]; exact hs _ ha'.2.2.1
  have hvp := (hv r).trans (L1_score hquad p hsix)
  have hdup := L1_duplicate ha'.1 (hs _ ha'.2.2.2.1) p
    (((hu.2.2.1 r hr).2).trans hpz) hvp
  rw [hpz] at hu
  exact ⟨p, hpd, hps, u, hu, r, hr, hdup⟩

open Filter in
theorem L1_uniform {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : ℕ → Type} (v₀ : ∀ t, V t) (G : ∀ t, V t → ℝ → Prop)
    (mono : ∀ t v a b, a ≤ b → G t v b → G t v a)
    (seq : ∀ v : ∀ t, V t, ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in (U : Filter ℕ), G t (v t) b) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in (U : Filter ℕ), ∀ v, G t v b := by
  classical
  let r (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have dec {m k : ℕ} (h : m ≤ k) : r k ≤ r m := by
    unfold r
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  have worst (t : ℕ) : ∃ v : V t, ∀ m ≤ t, (∃ w, ¬ G t w (r m)) → ¬ G t v (r m) := by
    let A := (Finset.range (t + 1)).filter fun m => ∃ w, ¬ G t w (r m)
    have mem (m : ℕ) (hm : m ≤ t) (he : ∃ w, ¬ G t w (r m)) : m ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he⟩
    by_cases ha : A.Nonempty
    · obtain ⟨k, hk, hmax⟩ := A.exists_max_image id ha
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hk).2
      exact ⟨v, fun m hm he hg => hv (mono _ _ _ _ (dec (hmax m (mem m hm he))) hg)⟩
    exact ⟨v₀ t, fun m hm he => (ha ⟨m, mem m hm he⟩).elim⟩
  choose v hv using worst
  obtain ⟨b, hb, hg⟩ := seq v
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hb
  refine ⟨r m, by unfold r; positivity, ?_⟩
  filter_upwards [hg, (eventually_ge_atTop m).filter_mono hu] with t ht hmt
  intro w
  by_contra h
  exact hv t m hmt ⟨w,h⟩ (mono t _ _ _ hm.le ht)

open Filter Topology in
theorem L1_close {U : Ultrafilter ℕ} {e : ℝ} (he : 0 < e) {P : PairTable} {A : ℕ → PairTable}
    (hp : ∀ i j, Tendsto (fun t => A t i j) (U : Filter ℕ) (𝓝 (P i j))) :
    ∀ᶠ t in (U : Filter ℕ), Close e (A t) P := by
  unfold Close
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have h := ((hp i j).sub_const (P i j)).abs
  rw [sub_self, abs_zero] at h
  exact (h.eventually_lt_const he).mono (fun _ ht => ht.le)

open Filter Topology in
theorem L1_positive {U : Ultrafilter ℕ} (P : Fin 4 → Fin 4 → PairTable)
    (A : ℕ → Fin 4 → Fin 4 → PairTable)
    (hp : ∀ i j a b, Tendsto (fun t => A t i j a b) (U : Filter ℕ) (𝓝 (P i j a b))) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ t in (U : Filter ℕ),
      ∀ i j a b, 0 < P i j a b → k < A t i j a b := by
  let I := Fin 4 × Fin 4 × C × C
  let g (p : I) := P p.1 p.2.1 p.2.2.1 p.2.2.2
  let B := Finset.univ.filter fun p : I => 0 < g p
  have ex : ∃ k : ℝ, 0 < k ∧ ∀ p ∈ B, k < g p := by
    by_cases h : B.Nonempty
    · obtain ⟨p, hpb, hle⟩ := B.exists_min_image g h
      have hpos := (Finset.mem_filter.mp hpb).2
      exact ⟨g p / 2, by linarith, fun q hq => by linarith [hle q hq]⟩
    exact ⟨1, by norm_num, fun p hp' => (h ⟨p,hp'⟩).elim⟩
  obtain ⟨k, hk, hle⟩ := ex
  refine ⟨k, hk, ?_⟩
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro a
  apply eventually_all.mpr
  intro b
  by_cases h : 0 < P i j a b
  · have h' : k < P i j a b := hle (i,j,a,b)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact ((hp i j a b).eventually_const_lt h').mono fun _ ht _ => ht
  exact Eventually.of_forall fun _ ht => (h ht).elim

theorem L1_weaken {a b e : ℝ} {A P : PairTable} (hab : a ≤ b)
    (h : Approx e b A P) : Approx e a A P :=
  ⟨h.1, fun i j hij => lt_of_le_of_lt hab (h.2 i j hij)⟩

open Filter Topology in
set_option maxHeartbeats 1200000 in
theorem L1_chart {U : Ultrafilter ℕ} {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    (hu : (U : Filter ℕ) ≤ atTop) (hn : ∀ t, 0 < N t)
    {P : (∀ t, Fin (N t)) → (∀ t, Fin (N t)) → PairTable}
    (hp : ∀ x y i j, Tendsto (fun t => tab (c t) (x t) (y t) i j)
      (U : Filter ℕ) (𝓝 (P x y i j)))
    {S : Set PairTable}
    (pair : ∀ x y : ∀ t, Fin (N t), (∀ᶠ t in (U : Filter ℕ), x t ≠ y t) → P x y ∈ S)
    (trip : ∀ x y z : ∀ t, Fin (N t),
      (∀ᶠ t in (U : Filter ℕ), x t ≠ y t ∧ x t ≠ z t ∧ y t ≠ z t) →
      ∃ T, Admissible S T ∧ xy T = P x y ∧ xz T = P x z ∧ yz T = P y z)
    (e : ℝ) (he : 0 < e) :
    ∃ k, 0 < k ∧ k ≤ e ∧ ∀ᶠ t in (U : Filter ℕ),
      (∀ x y, x ≠ y → ∃ Q ∈ S, Approx e k (tab (c t) x y) Q) ∧
      OnThree (c t) S (Approx e k) ∧ OnFour (c t) S e k := by
  let G (t : ℕ) (v : Fin 4 → Fin (N t)) (b : ℝ) :=
    ∃ D : Fin 4 → Fin 4 → PairTable,
      (∀ i j, v i ≠ v j → D i j ∈ S ∧ Approx e b (tab (c t) (v i) (v j)) (D i j)) ∧
      ∀ i j l, v i ≠ v j → v i ≠ v l → v j ≠ v l → ∃ T, Admissible S T ∧
        xy T = D i j ∧ xz T = D i l ∧ yz T = D j l
  have mono (t v a b) (hab : a ≤ b) (h : G t v b) : G t v a := by
    obtain ⟨D,hp',ht⟩ := h
    exact ⟨D, fun i j h' => ⟨(hp' i j h').1, L1_weaken hab (hp' i j h').2⟩, ht⟩
  have seq (v : ∀ t, Fin 4 → Fin (N t)) :
      ∃ b, 0 < b ∧ ∀ᶠ t in (U : Filter ℕ), G t (v t) b := by
    let x (i : Fin 4) (t : ℕ) := v t i
    let D (i j : Fin 4) := P (x i) (x j)
    let A (t : ℕ) (i j : Fin 4) := tab (c t) (v t i) (v t j)
    have close : ∀ᶠ t in (U : Filter ℕ), ∀ i j, Close e (A t i j) (D i j) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        L1_close (A := fun t => A t i j) he (hp (x i) (x j))
    obtain ⟨b,hb,positive⟩ := L1_positive D A (fun i j => hp (x i) (x j))
    have stable : ∀ᶠ t in (U : Filter ℕ), ∀ i j, v t i ≠ v t j →
        ∀ᶠ u in (U : Filter ℕ), v u i ≠ v u j := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases h : ∀ᶠ u in (U : Filter ℕ), v u i ≠ v u j
      · exact Eventually.of_forall fun _ _ => h
      exact (Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)).mono
        fun _ hh hne => (hh hne).elim
    refine ⟨b,hb,?_⟩
    filter_upwards [close, positive, stable] with t ht ht' h
    refine ⟨D, fun i j hne => ⟨pair (x i) (x j) (h i j hne), ht i j, ht' i j⟩, ?_⟩
    intro i j l hij hil hjl
    exact trip (x i) (x j) (x l) ((h i j hij).and ((h i l hil).and (h j l hjl)))
  obtain ⟨b,hb,got⟩ := L1_uniform hu (fun t _ => ⟨0,hn t⟩) G mono seq
  let k := min b e
  refine ⟨k, lt_min hb he, min_le_right _ _, ?_⟩
  filter_upwards [got] with t ht
  have ok (v : Fin 4 → Fin (N t)) := mono t v k b (min_le_left _ _) (ht v)
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨D, hd, -⟩ := ok ![x,y,y,y]
    exact ⟨D 0 1, hd 0 1 hxy⟩
  · intro x y z hxy hxz hyz
    obtain ⟨D, hd, ht'⟩ := ok ![x,y,z,z]
    obtain ⟨T,hT,h₁,h₂,h₃⟩ := ht' 0 1 2 hxy hxz hyz
    refine ⟨T,hT,?_⟩
    rw [h₁,h₂,h₃]
    exact ⟨(hd 0 1 hxy).2, (hd 0 2 hxz).2, (hd 1 2 hyz).2⟩
  intro v hv
  obtain ⟨D, hd, ht'⟩ := ok v
  exact ⟨D, fun i j hij => hd i j (hv.ne hij),
    fun i j l hij hil hjl => ht' i j l (hv.ne hij) (hv.ne hil) (hv.ne hjl)⟩

open Filter Topology in
theorem L1_absent {U : Ultrafilter ℕ} {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    {P : (∀ t, Fin (N t)) → (∀ t, Fin (N t)) → PairTable}
    (hp : ∀ x y i j, Tendsto (fun t => tab (c t) (x t) (y t) i j)
      (U : Filter ℕ) (𝓝 (P x y i j)))
    {S : Set PairTable}
    (rep : ∀ Q ∈ S, ∃ x y : ∀ t, Fin (N t), (∀ᶠ t in (U : Filter ℕ), x t ≠ y t) ∧ Q = P x y) :
    ∀ᶠ t in (U : Filter ℕ), (∀ x y, ¬ Opp (c t) x y) → ∀ Q ∈ S, ¬ Hits (1 / 800) Q := by
  by_cases h : ∀ Q ∈ S, ¬ Hits (1 / 800) Q
  · exact Eventually.of_forall fun _ _ => h
  push Not at h
  obtain ⟨Q,hQ,p,a,b,d⟩ := h
  obtain ⟨x,y,hd,rfl⟩ := rep Q hQ
  have hl : (1 : ℝ) / 1000 < 1 / 800 := by norm_num
  have aa := ((hp x y (p 0) (p 1)).add (hp x y (p 1) (p 0))).eventually_const_lt (hl.trans a)
  have bb := ((hp x y (p 2) (p 3)).add (hp x y (p 3) (p 2))).eventually_const_lt (hl.trans b)
  have dd := ((hp x y (p 4) (p 5)).add (hp x y (p 5) (p 4))).eventually_const_lt (hl.trans d)
  filter_upwards [hd,aa,bb,dd] with t hne ha hb hd'
  intro hn
  exact (hn (x t) (y t) ⟨hne,p,ha,hb,hd'⟩).elim

open Filter in
theorem L1_near {U : Ultrafilter ℕ} {N : ℕ → ℕ} {c : ∀ t, Paint (N t)} {S : Set PairTable}
    (chart : ∀ e : ℝ, 0 < e → ∃ k, 0 < k ∧ k ≤ e ∧ ∀ᶠ t in (U : Filter ℕ),
      (∀ x y, x ≠ y → ∃ Q ∈ S, Approx e k (tab (c t) x y) Q) ∧
      OnThree (c t) S (Approx e k) ∧ OnFour (c t) S e k)
    (absent : ∀ᶠ t in (U : Filter ℕ),
      (∀ x y, ¬ Opp (c t) x y) → ∀ Q ∈ S, ¬ Hits (1 / 800) Q)
    (e : ℝ) (he : 0 < e) :
    ∃ k, ∀ᶠ t in (U : Filter ℕ), Near (c t) e k S := by
  obtain ⟨r,hr,hre,ha⟩ := chart e he
  obtain ⟨k,hk,hkr,hb⟩ := chart r hr
  obtain ⟨b,_,_,hd⟩ := chart k hk
  refine ⟨k,?_⟩
  filter_upwards [ha,hb,hd,absent] with t a b' d ab
  refine ⟨⟨hk,hkr.trans hre⟩, ?_, ?_, ⟨r,hkr,hre,a.2.1,b'.2.2⟩, ?_, ab⟩
  · intro x y hxy
    obtain ⟨Q,hQ,h⟩ := a.1 x y hxy
    exact ⟨Q,hQ,L1_weaken hkr h⟩
  · intro x y z hxy hxz hyz
    obtain ⟨T,hT,h₁,h₂,h₃⟩ := a.2.1 x y z hxy hxz hyz
    exact ⟨T,hT,L1_weaken hkr h₁,L1_weaken hkr h₂,L1_weaken hkr h₃⟩
  intro x y z hxy hxz hyz
  obtain ⟨T,hT,h₁,h₂,h₃⟩ := d.2.1 x y z hxy hxz hyz
  exact ⟨T,hT,h₁.1,h₂.1,h₃.1⟩

open Filter Topology in
open scoped Classical in
set_option maxHeartbeats 1300000 in
theorem L1_extract {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    (hlarge : ∀ t, t + 1 ≤ N t) (hr : ∀ t, N t % 6 = 1) (hb : ∀ t, Balanced (c t))
    (hno : ∀ t, ¬ ∃ f, RainbowC6 (c t) f) (e : ℝ) (he : 0 < e) :
    ∃ t S k, Model S ∧ Near (c t) e k S := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hn (t : ℕ) : 0 < N t := by have := hlarge t; omega
  have hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop := by
    have h : Tendsto N (U : Filter ℕ) atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [(eventually_ge_atTop b).filter_mono hu] with t ht
      have := hlarge t
      omega
    exact tendsto_natCast_atTop_atTop.comp h
  choose P doub hp using fun x y => L1_pairs U hn hr hb hN x y
  let S : Set PairTable := {Q | ∃ x y : ∀ t, Fin (N t),
    (∀ᶠ t in (U : Filter ℕ), x t ≠ y t) ∧ Q = P x y}
  have rep : ∀ Q ∈ S, ∃ x y : ∀ t, Fin (N t),
      (∀ᶠ t in (U : Filter ℕ), x t ≠ y t) ∧ Q = P x y := fun _ h => h
  have pair (x y : ∀ t, Fin (N t)) (h : ∀ᶠ t in (U : Filter ℕ), x t ≠ y t) :
      P x y ∈ S := ⟨x,y,h,rfl⟩
  have ds (Q) (hQ : Q ∈ S) : Doubly Q := by
    obtain ⟨x,y,_,rfl⟩ := rep Q hQ
    exact doub x y
  have good (x y z : ∀ t, Fin (N t))
      (hd : ∀ᶠ t in (U : Filter ℕ), x t ≠ y t ∧ x t ≠ z t ∧ y t ≠ z t)
      (T : Cube) (ht : ∀ i j k, 0 ≤ T i j k) (a : xy T = P x y)
      (b : xz T = P x z) (d : yz T = P y z) : Admissible S T := by
    unfold Admissible
    rw [a,b,d]
    exact ⟨ht,pair x y (hd.mono fun _ h => h.1),pair x z (hd.mono fun _ h => h.2.1),
      pair y z (hd.mono fun _ h => h.2.2), L1_compatible hN hno hp x y z hd⟩
  have trip (x y z : ∀ t, Fin (N t))
      (hd : ∀ᶠ t in (U : Filter ℕ), x t ≠ y t ∧ x t ≠ z t ∧ y t ≠ z t) :
      ∃ T, Admissible S T ∧ xy T = P x y ∧ xz T = P x z ∧ yz T = P y z := by
    choose R rb rp rm using fun t => L1_observe (hn t) (hr t) (hb t) (x t) (y t)
    obtain ⟨T,_,ht,a,b,d⟩ := L1_triple hp x y z (fun t => R t (z t))
      (fun t => rb t (z t)) (fun t => rp t (z t))
    exact ⟨T,good x y z hd T ht a b d,a,b,d⟩
  have mix := L1_mix hn hr hb hN hp good
  have model : Model S := by
    refine ⟨ds, ?_, L1_capture hn hN hp ds rep mix⟩
    intro Q hQ
    obtain ⟨x,y,hxy,rfl⟩ := rep Q hQ
    obtain ⟨m,hm,_⟩ := mix x y hxy (fun _ => ∅)
    exact ⟨m,hm⟩
  obtain ⟨k,hk⟩ := L1_near (L1_chart hu hn hp pair trip) (L1_absent hp rep) e he
  obtain ⟨t,ht⟩ := hk.exists
  exact ⟨t,S,k,model,ht⟩

-- L1. Finitary extraction. k can depend on the instance.
theorem L1 (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n ≥ N, n % 6 = 1 → ∀ c : Paint n, Balanced c →
      (¬ ∃ f, RainbowC6 c f) → ∃ S k, Model S ∧ Near c e k S := by
  classical
  by_contra h
  have bad (t : ℕ) : ∃ n : ℕ, ∃ c : Paint n,
      t + 1 ≤ n ∧ n % 6 = 1 ∧ Balanced c ∧ (¬ ∃ f, RainbowC6 c f) ∧
        ¬ ∃ S k, Model S ∧ Near c e k S := by
    by_contra h'
    apply h
    refine ⟨t + 1, ?_⟩
    intro n hn hr c hb hno
    by_contra hbad
    exact h' ⟨n, c, hn, hr, hb, hno, hbad⟩
  choose N c hlarge hr hb hno hbad using bad
  obtain ⟨t,S,k,hm,hn⟩ := L1_extract hlarge hr hb hno e he
  exact hbad t ⟨S,k,hm,hn⟩

-- Successive lists after removing type 30. The indices are stages.
def NoLoops (P : PairTable) : Prop := ∀ i, P i i = 0

def Candidate (j : ℕ) (P : PairTable) : Prop :=
  Doubly P ∧ (Inside P ∨
    (Shape P 656 ∧ (6 ≤ j → NoLoops P)) ∨
    (Shape P 920 ∧ (5 ≤ j → NoLoops P)) ∨
    ((∃ a ∈ ([1880,1884,2012,4060] : List ℕ), Shape P a) ∧ NoLoops P) ∨
    (j < 1 ∧ Shape P 760) ∨ (j < 2 ∧ Shape P 662) ∨
    (j < 3 ∧ Shape P 692) ∨ (j < 4 ∧ Shape P 657))

open scoped Classical in
noncomputable def fivePerms : Finset Perm :=
  Finset.univ.filter fun p => Shape (pmatrix p) 684

theorem admissibleMono {S R : Set PairTable} {T : Cube} (h : Admissible S T)
    (hs : S ⊆ R) : Admissible R T :=
  ⟨h.1, hs h.2.1, hs h.2.2.1, hs h.2.2.2.1, h.2.2.2.2⟩

theorem fitsMono {S R : Set PairTable} {P : PairTable} {m : Mix} (h : Fits S P m)
    (hs : S ⊆ R) : Fits R P m :=
  ⟨h.1, h.2.1, fun l hl => ⟨admissibleMono (h.2.2.1 l hl).1 hs,
    (h.2.2.1 l hl).2⟩, h.2.2.2⟩

-- L2a through L2e quantify only over bounded arrays, including the 434 slots.
theorem L2a_aux1 {α : Type} [Fintype α] (f : α → ℝ) (h : ∀ x, 0 ≤ f x)
    (a : α) : f a ≤ ∑ i, f i :=
  Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ _)

theorem L2a_aux2 {Q : PairTable} (h : Doubly Q) (x y : C)
    (h0 : ∀ z, z ≠ y → ¬ 0 < Q x z) : Q x y = 1 := by
  have h1 := h.2.1 x
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _) (fun z _ hz =>
    le_antisymm (not_lt.mp (h0 z hz)) (h.1 _ _))] at h1
  exact h1

theorem L2a_aux3 {Q : PairTable} {x y : C} (h : Edge Q x y) : Edge Q y x :=
  ⟨h.1.symm, by rw [add_comm]; exact h.2⟩

theorem L2a_aux4 {Q : PairTable} {x y : C} (h : Edge Q x y) :
    0 < Q x y ∨ 0 < Q y x := by
  by_contra! hn
  linarith [h.2]

theorem L2a_aux5 {S : Set PairTable} {m : Mix} {P : PairTable} (h : Fits S P m)
    {i j : C} (hij : 0 < P i j) (k : C) :
    ∃ l, 0 < m.w l ∧ 0 < m.t l i j k := by
  have nn (l : Slot) (_ : l ∈ Finset.univ) : 0 ≤ m.w l * m.t l i j k := by
    rcases (h.1 l).eq_or_lt with hl | hl
    · rw [← hl, zero_mul]
    exact mul_nonneg hl.le ((h.2.2.1 l hl).1.1 i j k)
  have hs : 0 < ∑ l, m.w l * m.t l i j k := by
    rw [h.2.2.2]; exact div_pos hij (by norm_num)
  obtain ⟨l, -, hh⟩ := (Finset.sum_pos_iff_of_nonneg nn).mp hs
  refine ⟨l, ?_, pos_of_mul_pos_right hh (h.1 _)⟩
  rcases (h.1 l).eq_or_lt with he | he
  · rw [← he, zero_mul] at hh; exact (lt_irrefl _ hh).elim
  exact he

theorem L2a_aux6 {S : Set PairTable} {m : Mix} {P : PairTable} (h : Fits S P m)
    {i j : C} (hij : 0 < P i j) (k : C) :
    (∑ l, m.w l * (m.t l i j k / P i j)) = 1 / 6 := by
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, h.2.2.2]
  field_simp

theorem L2a_aux7 {n m B b : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (h0 : B % 2^n = b) (h1 : B / 2^n = B % 2^(m-n)) (z : ℕ) (hz : z < m) :
    B.testBit z = b.testBit (z % n) := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases he : z < n
    · rw [Nat.mod_eq_of_lt he, ← h0, Nat.testBit_mod_two_pow]
      simp [he]
    have eq := congrArg (fun x : ℕ => x.testBit (z-n)) h1
    simp only [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.sub_add_cancel
      (show n ≤ z by omega), decide_eq_true (show z - n < m - n by omega),
      Bool.true_and] at eq
    rw [eq, ih (z-n) (by omega) (by omega), ← Nat.mod_eq_sub_mod (by omega : z ≥ n)]

theorem L2a_aux8 (f : C → ℕ) (z : ℕ) :
    (f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5).testBit z = true ↔
    ∃ i, (f i).testBit z = true := by
  simp only [Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro (((((h|h)|h)|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    exact ⟨5,h⟩
  rintro ⟨i,hi⟩
  fin_cases i <;> simp at hi <;> tauto

theorem L2a_aux9 (f : C → ℕ) (z : ℕ) :
    (f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5).testBit z = true ↔
    ∀ i, (f i).testBit z = true := by
  simp only [Nat.testBit_and, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩ i
    fin_cases i <;> assumption
  intro h
  exact ⟨⟨⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩,h 4⟩,h 5⟩

theorem L2a_aux10 {x y r s v w : C}
    (h1 : x < y) (h2 : r < s) (h3 : v < w)
    (a : x ≠ r) (b : x ≠ s) (c : y ≠ r) (d : y ≠ s)
    (e : x ≠ v) (f : x ≠ w) (g : y ≠ v) (h : y ≠ w)
    (i : r ≠ v) (j : r ≠ w) (k : s ≠ v) (l : s ≠ w) :
    Function.Injective ![x,y,r,s,v,w] := by
  have := h1.ne
  have nr := h2.ne
  have nv := h3.ne
  intro m n
  fin_cases m <;> fin_cases n <;> simp <;> grind

theorem L2a_aux11 (n : ℕ) (A : ℕ → Bool) :
    ∃ z, z < 2^n ∧ ∀ i, i < n → z.testBit i = A i := by
  induction n generalizing A with
  | zero => exact ⟨0,by decide,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨b,hb,he⟩ := ih (fun i => A (i+1))
    refine ⟨2*b + (if A 0 then 1 else 0),?_,?_⟩
    · rw [Nat.pow_succ]; split <;> omega
    intro i hi
    cases i with
    | zero => rw [Nat.testBit_zero]; cases A 0 <;> simp
    | succ i =>
      rw [Nat.testBit_succ,show (2*b + (if A 0 then 1 else 0))/2 = b by split <;> omega]
      exact he i (by omega)

theorem L2a_aux12 {α : Type} (l : List α) (f : α → ℕ) {z : ℕ}
    (h : (l.foldr (fun i v => f i ||| v) 0).testBit z = true) :
    ∃ i ∈ l, (f i).testBit z = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hh|hh
    · exact ⟨a,by simp,hh⟩
    obtain ⟨i,hi,he⟩ := ih hh
    exact ⟨i,List.mem_cons_of_mem _ hi,he⟩

theorem L2a_aux13 (z b : ℕ) (hz : z < 32768) (hb : b < 15) :
    let u := 2^32768-1
    let p := 2^b
    let v := (2^p-1) * 2^p
    let w := (u / (2^(p*2)-1)) * v
    w.testBit z = z.testBit b := by
  intro u p v w
  have hh : ∀ i : Fin 15, let p := 2^i.val; let v := (2^p-1) * 2^p
      let w := (u / (2^(p*2)-1)) * v
      0 < p * 2 ∧ p * 2 ≤ 32768 ∧ w % 2^(p*2) = v ∧ w / 2^(p*2) = w % 2^(32768-p*2) := by
    decide +kernel
  have h1 : 0 < p * 2 ∧ p * 2 ≤ 32768 ∧ w % 2^(p*2) = v ∧
      w / 2^(p*2) = w % 2^(32768-p*2) := hh ⟨b,hb⟩
  rw [L2a_aux7 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 z hz]
  unfold v
  rw [Nat.testBit_mul_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_eq_decide_div_mod_eq]
  change _ = decide (z / p % 2 = 1)
  rw [← Nat.mod_mul_right_div_self z p 2]
  have lt := Nat.mod_lt z h1.1
  have hp : 0 < p := by omega
  let r := z % (p*2)
  have h2 : r / p = 1 ↔ p ≤ r := by
    have le : r / p < 2 := Nat.div_lt_of_lt_mul lt
    have lo : r / p < 1 ↔ r < p := by rw [Nat.div_lt_iff_lt_mul hp,one_mul]
    omega
  change (decide (p ≤ r) && decide (r - p < p)) = decide (r / p = 1)
  simp [h2, show r - p < p by omega]

theorem L2a_aux14 (T : Cube) (ht : ∀ x y z, 0 ≤ T x y z)
    (tx : ∀ x, ∑ y, ∑ z, T x y z = 1) (ty : ∀ y, ∑ x, ∑ z, T x y z = 1)
    (tz : ∀ z, ∑ x, ∑ y, T x y z = 1)
    (W : C → C → C → ℤ) (m : ℤ) (u v w : C → ℤ)
    (hu : ∑ x, u x = 0) (hv : ∑ y, v y = 0) (hw : ∑ z, w z = 0)
    (hh : ∀ x y z, 0 < T x y z → 0 ≤ m * W x y z + u x + v y + w z) :
    let s := ∑ x, ∑ y, ∑ z, (W x y z : ℝ) * T x y z
    0 ≤ m * s ∧ (m * s = 0 →
      ∀ x y z, 0 < T x y z → m * W x y z + u x + v y + w z = 0) := by
  intro s
  let F (x y z : C) := ((m * W x y z + u x + v y + w z : ℤ) : ℝ) * T x y z
  have hf (x y z : C) : 0 ≤ F x y z := by
    unfold F
    rcases (ht x y z).eq_or_lt with h|h
    · rw [← h,mul_zero]
    exact mul_nonneg (Int.cast_nonneg (hh x y z h)) h.le
  have eq : ∑ x, ∑ y, ∑ z, F x y z = m * s := by
    have h1 : ∑ x, ∑ y, ∑ z, (u x : ℝ) * T x y z = 0 := by
      simp_rw [← Finset.mul_sum,tx,mul_one]
      exact_mod_cast hu
    have h2 : ∑ x, ∑ y, ∑ z, (v y : ℝ) * T x y z = 0 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,ty,mul_one]
      exact_mod_cast hv
    have h3 : ∑ x, ∑ y, ∑ z, (w z : ℝ) * T x y z = 0 := by
      have sc (x : C) : (∑ y, ∑ z, (w z : ℝ) * T x y z) =
          ∑ z, ∑ y, (w z : ℝ) * T x y z := Finset.sum_comm
      simp_rw [sc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,tz,mul_one]
      exact_mod_cast hw
    simp only [F,s,Int.cast_add,Int.cast_mul,add_mul,Finset.sum_add_distrib,h1,h2,h3,
      add_zero,mul_assoc,Finset.mul_sum]
  rw [← eq]
  have nn (x y) : 0 ≤ ∑ z, F x y z := Finset.sum_nonneg fun z _ => hf x y z
  have n (x) : 0 ≤ ∑ y, ∑ z, F x y z := Finset.sum_nonneg fun y _ => nn x y
  refine ⟨Finset.sum_nonneg fun x _ => n x,?_⟩
  intro h x y z hp
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => n x)).mp h x (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => nn x y)).mp h1 y (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hf x y z)).mp h2 z (Finset.mem_univ _)
  have hh' := (mul_eq_zero.mp h3).resolve_right hp.ne'
  exact_mod_cast hh'

theorem L2a_aux15 {m : Mix} {P : PairTable} {S : Set PairTable} (h : Fits S P m)
    (p : Perm) (W : C → C → C → ℤ) (hw : ∀ x y, ∑ z, W x y z = 0) :
    let F (l : Slot) := ∑ x, ∑ y, ∑ z, (W x y z : ℝ) * m.t l (p x) (p y) (p z)
    (∀ l, 0 < m.w l → 0 ≤ F l) → ∀ l, 0 < m.w l → F l = 0 := by
  intro F nn l hl
  have eq (x y z : C) : (∑ i, m.w i * ((W x y z : ℝ) * m.t i (p x) (p y) (p z))) =
      W x y z * (P (p x) (p y) / 6) := by
    rw [← h.2.2.2 (p x) (p y) (p z), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have ev (x y : C) : (∑ i, ∑ z, m.w i * ((W x y z : ℝ) * m.t i (p x) (p y) (p z))) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [eq]
    rw [← Finset.sum_mul,← Int.cast_sum, hw,Int.cast_zero,zero_mul]
  have ev' (x : C) : (∑ i, ∑ y, ∑ z, m.w i * ((W x y z : ℝ) * m.t i (p x) (p y) (p z))) = 0 := by
    rw [Finset.sum_comm]
    simp [ev]
  have total : ∑ i, m.w i * F i = 0 := by
    simp only [F,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [ev']
  have pos (i : Slot) (_ : i ∈ Finset.univ) : 0 ≤ m.w i * F i := by
    rcases (h.1 i).eq_or_lt with e|e
    · rw [← e,zero_mul]
    exact mul_nonneg e.le (nn i e)
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg pos).mp total l
    (Finset.mem_univ _))).resolve_left hl.ne'

theorem L2a_aux16 {P : PairTable} (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (684 : ℕ).testBit (bitIndex i k) = true))
    (x y : C) :
    Edge P (p x) (p y) ↔
      (decide (x ≠ y) && (684 : ℕ).testBit (bitIndex (min x y) (max x y))) = true := by
  by_cases h : x = y
  · simp [h,Edge]
  rw [decide_eq_true h, Bool.true_and]
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [min_eq_left hl.le,max_eq_right hl.le]; exact hs x y hl
  rw [min_eq_right hl.le,max_eq_left hl.le,← hs y x hl]
  exact ⟨L2a_aux3,L2a_aux3⟩


-- Checks travel with the sublists they certify. Each subtype projection
-- gives a proof for exactly its own part of the input.
theorem L2a_aux17 {s t : List ℕ} {f : ℕ → Bool} (h : s.all f = true) (k : t.all f = true) :
    (s ++ t).all f = true := by rw [List.all_append, h, k]; rfl

-- One coordinate for each unordered pair. The two sides of the cover
-- can be read independently and never need diagonal entries.
def L2a_aux18 (a U : ℕ) (f : C → C → ℕ) : ℕ :=
  (if a.testBit 0 then U else f 0 1) &&&
  (if a.testBit 1 then U else f 0 2) &&&
  (if a.testBit 2 then U else f 0 3) &&&
  (if a.testBit 3 then U else f 0 4) &&&
  (if a.testBit 4 then U else f 0 5) &&&
  (if a.testBit 5 then U else f 1 2) &&&
  (if a.testBit 6 then U else f 1 3) &&&
  (if a.testBit 7 then U else f 1 4) &&&
  (if a.testBit 8 then U else f 1 5) &&&
  (if a.testBit 9 then U else f 2 3) &&&
  (if a.testBit 10 then U else f 2 4) &&&
  (if a.testBit 11 then U else f 2 5) &&&
  (if a.testBit 12 then U else f 3 4) &&&
  (if a.testBit 13 then U else f 3 5) &&&
  (if a.testBit 14 then U else f 4 5)

theorem L2a_aux19 (a U : ℕ) (f : C → C → ℕ) (z : ℕ)
    (h : (L2a_aux18 a U f).testBit z = true) (x y : C) (hxy : x < y) :
    let adj (b : ℕ) (i j : C) := decide (i ≠ j) && b.testBit (bitIndex (min i j) (max i j))
    (if adj a x y then U else f x y).testBit z = true := by
  intro adj
  unfold adj
  rw [min_eq_left hxy.le, max_eq_right hxy.le, decide_eq_true hxy.ne, Bool.true_and]
  simp only [L2a_aux18, Nat.testBit_and, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e0,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,e7⟩,e8⟩,e9⟩,e10⟩,e11⟩,e12⟩,e13⟩,e14⟩ := h
  fin_cases x <;> fin_cases y <;> first | (exfalso; revert hxy; decide) | assumption

def L2a_aux20 (b : ℕ) : Prop :=
  let adj (b : ℕ) (x y : C) :=
    decide (x ≠ y) && b.testBit (bitIndex (min x y) (max x y))
  let W (x y k : C) : ℤ :=
    if x = 5 ∨ y = 5 then 0
    else if x = y then
      if k = 5 then -8 else if k = x then 4 else if adj 684 x k then 0 else 2
    else if adj 684 x y then
      if k = 5 then -6 else if k = x ∨ k = y then 2
      else if adj 684 x k || adj 684 y k then 1 else 0
    else 0
  let f : C → C := ![4,5,1,3,2,0]
  let g : C → C := ![3,2,5,1,4,0]
  let good (i j : C) (mode : ℕ) (x y k : C) :=
    if mode = 0 then ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)
    else (x = y → W x y k ≠ 2) ∧ ¬ (y = 0 ∧ k = 0) ∧
      (if mode = 1 then x = 5 → k = 5
       else (x ≠ y ∨ x = 5) → k = (if mode = 2 then f x else g x))
  let ba (b : ℕ) := b % 32768
  let bd (b : ℕ) := (b >>> 15) % 32768
  let bm (b : ℕ) := (((b >>> 30) % 256 : ℕ) : ℤ)
  let bu (b : ℕ) (t : ℕ) (x : C) := (((b >>> (46+8*(6*t+x.val))) % 256 : ℕ) : ℤ) - 128
  let bi (b : ℕ) := (⟨((b >>> 38) % 8) % 6, Nat.mod_lt _ (by decide)⟩ : C)
  let bj (b : ℕ) := (⟨((b >>> 41) % 8) % 6, Nat.mod_lt _ (by decide)⟩ : C)
  let bk (b : ℕ) := (b >>> 44) % 4
  let a := ba b; let d := bd b; let m := bm b
  let u := bu b 0; let v := bu b 1; let w := bu b 2
  let i := bi b; let j := bj b; let mode := bk b
  0 ≤ m ∧ (m = 0 → mode = 0) ∧ (mode = 0 → adj 684 i j = true) ∧
      u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 0 ∧
      v 0 + v 1 + v 2 + v 3 + v 4 + v 5 = 0 ∧
      w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 0 ∧
      ∀ x y : C, (x = y ∨ adj 684 x y = true) →
        ∀ k : C, (x = k ∨ adj a x k = true) → (y = k ∨ adj d y k = true) →
        let e := m * W x y k + u x + v y + w k
        0 ≤ e ∧ (e = 0 → good i j mode x y k)


theorem L2a_aux21 {s t : List ℕ} (h : ∀ b ∈ s, L2a_aux20 b) (k : ∀ b ∈ t, L2a_aux20 b) :
    ∀ b ∈ s ++ t, L2a_aux20 b :=
  fun b hb => (List.mem_append.mp hb).elim (h b) (k b)

def L2a_aux22 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x20202020202020202020202020202020202006007fff8000,0x202020202020202020202020202020202020060040007fff,0x2020202020202020202020202020201fe02046005fff8001,0x2020202020202020201fe02060202020202006004000bfff,0x202020202020202020202020202020202020084036bf8010,0x202020202020202020202020202020202020084000086d7f,0x202020202020202020202020202020202020068016bf8011,0x20202020202020202020202020202020202006800008ad7f,0x20202020202020202020202020201fe0202046004fff8023,0x20202020202020201fe02020602020202020060040119fff], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux23 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x2020202020201fdfde5fdfe2e05a5be06069460186bf8033,0x202020202020205a5be060695fdfde5fdfe2c60180198d7f,0x20e0e0e0dddf60a0a0a09f1f1edd64e1dedec601abff8042,0x20e0e0e0dddf5edd64e1dedee0a0a0a09f1f0601802157ff,0x202020202020202020202020202020202020084032bf8050,0x20202020202020202020202020202020202008400028657f,0x202020202020202020202020202020202020084022bf8052,0x20202020202020202020202020202020202008400029457f,0x20a09da0a0a09edee05ee1e1e0dadf5ae0e9c60192bf8055,0x20a09da0a0a0a0dadf5ae0e9dedee05ee1e1c601802aa57f], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux24 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x202020202020202020202020201fa060202046004bff8067,0x202020202020201fa06020206020202020200600403397ff,0x23a39a9da0a0a0e0df5ddde3ded5e061e4e4c60182bf8077,0x23a39a9da0a09ed5e061e4e4e0e0df5ddde3c601803b857f,0x202020202020202020202020202020202020068034bb8110,0x202020202020202020202020202020202020068000886977,0x202020202020202020202020202020202020080014bb8111,0x20202020202020202020202020202020202008000088a977,0x2626261a1a1a1e5e5fde616467d5d464e4e4c601a4bb8112,0x2626261a1a1a27d5d464e4e4de5e5fde6164460180894977], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux25 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x202020202020202020202020202020202020080004bb8133,0x202020202020202020202020202020202020080000998977,0x28281c191f1c1edee05ee1e1e55360e262624601a0bb8152,0x28281c191f1c255360e262625edee05ee1e1c60180a94177,0x202020202020202020202020202020202020080000bb8177,0x2020202020201f9fa05fa061209f1fdfe0a08600db7f8445,0x202020202020209f1fdfe0a09f9fa05fa0610600c222b6ff,0x1f9f9f9fa29f9ededee061e1e1dedbdd5beac441b23f8450,0x1f9f9f9fa29fa1dedbdd5beadededee061e1c4418228647f,0x21211b241e211e5e5fe15fe2e0dadf5ae2684801923f8455], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux26 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x21211b241e2120dadf5ae2685e5e5fe15fe2c801822aa47f,0x1fdfdf6060e060a0a01f1fa09fdf5fe060e046010b7f846f,0x1fdfdf6060e05fdf5fe060e060a0a01f1fa08601023796ff,0x22de5e5fdfe15fdfdf1fe0a15f1f1fe09fe20600c23f847f,0x2121211f9ca11edee35ee1dee061dedbe95a4601bc7b8500,0x2121211f9ca12061dedbe95a5edee35ee1dec601828078f7,0x22e2e2e15cd9df9fa29fa11e1de0dddae6e246019c7b8501,0x22e2e2e15cd9dde0dddae6e25f9fa29fa11e06018280b8f7,0x212121211c9f9f9fa1dfa05f9f9f9ee0641e0600ec7b850a,0x212121211c9f9f9f9ee0641e1f9fa1dfa05f8600c28558f7], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux27 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x2020202020202020202020202020202020200680343b8510,0x202020202020202020202020202020202020068002886877,0x2020202020202020202020202020202020200680143b8511,0x20202020202020202020202020202020202006800288a877,0x215f615f9f5f9fdfe01fe060a0e01e2060a08600643b851a,0x215f615f9f5fa0e01e2060a09fdfe01fe0608600428d4877,0x24dd64dededbdddde0e3e0df5da21aa3a0a206018c7b852b,0x24dd64dededbdda21aa3a0a21ddde0e3e0df4601829598f7,0x2363635bdbded7576364e3666a1f939fa122a001843b853b,0x2363635bdbdeea1f939fa12297576364e3667001829d8877], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux28 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x2020202020201f9fa05fa061209f1fdfe0a08600d87b8545,0x202020202020209f1fdfe0a09f9fa05fa0610600c2a2b0f7,0x21615ce21e60a0e0e19de01f5e1ee360629d4600e87b854a,0x21615ce21e609e1ee360629d60e0e19de01f4600c2a550f7,0x23a397a697a39edee05ee1e1ddd7e854e6e6c601b03b8550,0x23a397a697a39dd7e854e6e6dedee05ee1e1c60182a86077,0x20605ee060605e9ea0e020e1a15e5f1d9fe44600d03b8555,0x20605ee06060615e5f1d9fe45e9ea0e020e18600c2aaa077,0x231f1ea01fa01fdfdfdfe060e05f605fe0604600a03b855a,0x231f1ea01fa0205f605fe0605fdfdfdfe060c60082ad4077], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux29 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x1f1f1f20a2209f5f60dddf63e1dbdee061e1c604887b856f,0x1f1f1f20a220a1dbdee061e1df5f60dddf63c60482b790f7,0x20202020202020202020202020202020202006003c998900,0x202020202020202020202020202020202020060004807933,0x20202020202020202020202020202020202006001c998901,0x20202020202020202020202020202020202006000480b933,0x2323231d1d1d206060605ee062d9d9e2e462c600f4998910,0x2323231d1d1d22d9d9e2e462e06060605ee04600c4886933,0x202020202020202020202020202020202020080014998911,0x20202020202020202020202020202020202008000488a933], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux30 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x20202020202020202020202020202020202006000c998923,0x202020202020202020202020202020202020060004919933,0x202020202020202020202020202020202020060004998933,0x202020202020202020202020202020202020080038998940,0x202020202020202020202020202020202020080004a07133,0x202020202020202020202020202020202020080028998942,0x202020202020202020202020202020202020080004a15133,0x20e0de5fe0dfe121211e211e1e5c61e16260460098998945,0x20e0de5fe0dfde5c61e162606121211e211e060084a2b133,0x266658da60605e9ea19ea1a1a1555fe164644601b0998950], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux31 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x266658da606061555fe164645e9ea19ea1a1860184a86133,0x24a4a49b9b9ba16153e16464635461e063634601a0998952,0x24a4a49b9b9ba35461e06363616153e16464460184a94133,0x202020202020202020202020202020202020080010998955,0x202020202020202020202020202020202020080004aaa133,0x209da0a0a0a0a0e0e0dedf5fdedfe061e1ddc600b8198d40,0x209da0a0a0a09edfe061e1dde0e0e0dedf5fc60086a07033,0x21da61e1e1dee121211f9e1f9d5ee06661dbc60198198d45,0x21da61e1e1dedd5ee06661dbe121211f9e1f860186a2b033,0x236355e35d635e9ea55e9f601e5ce39c22e2c600f0198d50], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux32 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x236355e35d635e5ce39c22e2de9ea55e9f600600c6a86033,0x222222209f1a9f5f5f5f60e25edd605bdee94601b23796d0,0x222222209f1a9edd605bdee95f5f5f5f60e246018b68646f,0x231f601f5ea01f9f9fa060611d9fe15f1fe2c600d23796d5,0x231f601f5ea01d9fe15f1fe2df9f9fa060610600cb6aa46f,0x20202020202020202020202020202020202010004b7796ef,0x22625fdf5e5e5fdfdfdfe060de20201fa1218600b4339710,0x22625fdf5e5e5e20201fa1219fdfdfdfe060c6008b886867,0x22e2e2e156dfdb9ba024a1a321dbdbda61eac60194339711,0x22e2e2e156dfe1dbdbda61eadb9ba024a1a306018b88a867], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux33 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x2421dedf9e1e1f9fa05fa1205ca0606121210600e433971a,0x2421dedf9e1e1ca0606121211f9fa05fa1204600cb8d4867,0x20202020202020202020202020202020202006003c919900,0x20202020202020202020202020202020202006000c807923,0x20202020202020202020202020202020202006001c919901,0x20202020202020202020202020202020202006000c80b923,0x242424181824226262625f57e5d3d3e5e8e44601b4919910,0x24242418182425d3d3e5e8e4626262625f57c6018c886923,0x202020202020202020202020202020202020080014919911,0x20202020202020202020202020202020202008000c88a923], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux34 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x20202020202020202020202020202020202006000c919923,0x22dfdcdb62e2e4241e1c9e1f995c5f686b57c601b89199c0,0x22dfdcdb62e2d95c5f686b57e4241e1c9e1f86018ce07123,0x22e2e2dce159df9f9c9fa2a29f5adde3e6ddc601a89199c2,0x22e2e2dce159df5adde3e6dddf9f9c9fa2a286018ce15123,0x21dfe05fdfdedfdfe05fe060609fe05fa0200600709199d0,0x21dfe05fdfdee09fe05fa0201fdfe05fe06046004ce86123,0x20202020202020202020202020202020202008403688a810,0x202020202020202020202020202020202020084014086d11,0x20202020202020202020202020202020202008001688a811], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux35 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x20202020202020202020202020202020202008001408ad11,0x20202020202020202020202020202020202008402688a812,0x202020202020202020202020202020202020084014094d11,0x20202020202020202020202020202020202008403288a850,0x202020202020202020202020202020202020084014286511,0x20202020202020202020202020202020202008402288a852,0x202020202020202020202020202020202020084014294511,0x2a2a2418181820e0e0e0dddf674f61616462c601b488a910,0x2a2a24181818274f61616462e0e0e0e0dddf460194886911,0x20202020202020202020202020202020202008001488a911], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux36 : {s : List ℕ // ∀ b ∈ s, L2a_aux20 b} :=
  ⟨[0x2626261a1a1a216153e2e2e464d2e0636361c601a488a912,0x2626261a1a1a24d2e0636361e16153e2e2e4460194894911,0x20202020202020202020202020202020202008001608ac11,0x20202020202020202020202020202020202004403208ac50,0x202020202020202020202020202020202020044016286411,0x27272115271522e2e2e2d3e1685062625f63c601b408ad10,0x272721152715285062625f63e2e2e2e2d3e1460196886811,0x2d271b1b1b1b21615fe15e5e63dddf5de0e0c601b4886910], by unfold L2a_aux20; decide +kernel⟩
def L2a_aux37 := (((L2a_aux22.val ++ (L2a_aux23.val ++ L2a_aux24.val)) ++ ((L2a_aux25.val ++ L2a_aux26.val) ++ (L2a_aux27.val ++ L2a_aux28.val))) ++ (((L2a_aux29.val ++ L2a_aux30.val) ++ (L2a_aux31.val ++ L2a_aux32.val)) ++ ((L2a_aux33.val ++ L2a_aux34.val) ++ (L2a_aux35.val ++ L2a_aux36.val))))
theorem L2a_aux38 : ∀ b ∈ L2a_aux37, L2a_aux20 b := (L2a_aux21 (L2a_aux21 (L2a_aux21 L2a_aux22.property (L2a_aux21 L2a_aux23.property L2a_aux24.property)) (L2a_aux21 (L2a_aux21 L2a_aux25.property L2a_aux26.property) (L2a_aux21 L2a_aux27.property L2a_aux28.property))) (L2a_aux21 (L2a_aux21 (L2a_aux21 L2a_aux29.property L2a_aux30.property) (L2a_aux21 L2a_aux31.property L2a_aux32.property)) (L2a_aux21 (L2a_aux21 L2a_aux33.property L2a_aux34.property) (L2a_aux21 L2a_aux35.property L2a_aux36.property))))

def L2a_aux39 : PLift (
  let adj (b : ℕ) (x y : C) :=
    decide (x ≠ y) && b.testBit (bitIndex (min x y) (max x y))
  let autos : List (C → C) := [![0,1,2,3,4,5],
    ![0,2,1,4,3,5],
    ![1,0,3,2,4,5],
    ![1,3,0,4,2,5],
    ![2,0,4,1,3,5],
    ![2,4,0,3,1,5],
    ![3,1,4,0,2,5],
    ![3,4,1,2,0,5],
    ![4,2,3,0,1,5],
    ![4,3,2,1,0,5]]
  let ba (b : ℕ) := b % 32768
  let bd (b : ℕ) := (b >>> 15) % 32768
  let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
  let U := 2^32768-1
  let X (b : ℕ) := (U / (2^(2^b*2)-1)) * ((2^(2^b)-1) * 2^(2^b))
  let B (x y : C) := X (bitIndex (min x y) (max x y))
  let ban (v w : C) := ex fun x => ex fun y =>
    if x < y && adj 684 x y then ex fun r => ex fun s =>
      if r < s && x != r && x != s && y != r && y != s &&
          x != v && x != w && y != v && y != w &&
          r != v && r != w && s != v && s != w then B r s
      else 0
    else 0
  let covers (q : C → C) (a d : ℕ) :=
    L2a_aux18 a U (fun x y => U ^^^ B (q x) (q y)) &&&
    L2a_aux18 d U (fun x y => ban (q x) (q y))
  L2a_aux37.foldr (fun b l => (autos.foldr (fun q r =>
      covers q (ba b) (bd b) ||| r) 0) ||| l) 0 = U) := ⟨by decide +kernel⟩

theorem L2a_aux40 {P Q R : PairTable} (com : Compatible P Q R) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (684 : ℕ).testBit (bitIndex i k) = true)) :
  let adj (b : ℕ) (x y : C) :=
    decide (x ≠ y) && b.testBit (bitIndex (min x y) (max x y))
  let W (x y k : C) : ℤ :=
    if x = 5 ∨ y = 5 then 0
    else if x = y then
      if k = 5 then -8 else if k = x then 4 else if adj 684 x k then 0 else 2
    else if adj 684 x y then
      if k = 5 then -6 else if k = x ∨ k = y then 2
      else if adj 684 x k || adj 684 y k then 1 else 0
    else 0
  let f : C → C := ![4,5,1,3,2,0]
  let g : C → C := ![3,2,5,1,4,0]
  let good (i j : C) (mode : ℕ) (x y k : C) :=
    if mode = 0 then ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)
    else (x = y → W x y k ≠ 2) ∧ ¬ (y = 0 ∧ k = 0) ∧
      (if mode = 1 then x = 5 → k = 5
       else (x ≠ y ∨ x = 5) → k = (if mode = 2 then f x else g x))
  ∃ q : Perm, q 5 = 5 ∧ (∀ x y, adj 684 (q x) (q y) = adj 684 x y) ∧
    (∀ x y k, W (q x) (q y) (q k) = W x y k) ∧
    ∃ (m : ℤ) (u v w : C → ℤ) (i j : C) (mode : ℕ),
      0 ≤ m ∧ (m = 0 → mode = 0) ∧ (mode = 0 → adj 684 i j = true) ∧
      (∑ x, u x) = 0 ∧ (∑ x, v x) = 0 ∧ (∑ x, w x) = 0 ∧
      ∀ x y k : C, (x = y ∨ adj 684 x y = true) →
        (x = k ∨ Edge Q (p (q x)) (p (q k))) → (y = k ∨ Edge R (p (q y)) (p (q k))) →
        let e := m * W x y k + u x + v y + w k
        0 ≤ e ∧ (e = 0 → good i j mode x y k) := by
  intro adj W f g good
  let autos : List (C → C) := [![0,1,2,3,4,5],
    ![0,2,1,4,3,5],
    ![1,0,3,2,4,5],
    ![1,3,0,4,2,5],
    ![2,0,4,1,3,5],
    ![2,4,0,3,1,5],
    ![3,1,4,0,2,5],
    ![3,4,1,2,0,5],
    ![4,2,3,0,1,5],
    ![4,3,2,1,0,5]]
  let blocks := L2a_aux37
  let ba (b : ℕ) := b % 32768
  let bd (b : ℕ) := (b >>> 15) % 32768
  let bm (b : ℕ) := (((b >>> 30) % 256 : ℕ) : ℤ)
  let bu (b : ℕ) (t : ℕ) (x : C) := (((b >>> (46+8*(6*t+x.val))) % 256 : ℕ) : ℤ) - 128
  let bi (b : ℕ) := (⟨((b >>> 38) % 8) % 6, Nat.mod_lt _ (by decide)⟩ : C)
  let bj (b : ℕ) := (⟨((b >>> 41) % 8) % 6, Nat.mod_lt _ (by decide)⟩ : C)
  let bk (b : ℕ) := (b >>> 44) % 4
  have real : ∀ q ∈ autos, (∀ x y, q x = q y → x = y) ∧ q 5 = 5 ∧
      (∀ x y, adj 684 (q x) (q y) = adj 684 x y) ∧
      ∀ x y z, W (q x) (q y) (q z) = W x y z := by
    have check : autos.all (fun q => decide ((∀ x y, q x = q y → x = y) ∧ q 5 = 5 ∧
      (∀ x y, adj 684 (q x) (q y) = adj 684 x y) ∧
      ∀ x y z, W (q x) (q y) (q z) = W x y z)) = true := by decide +kernel
    exact fun q hq => of_decide_eq_true ((List.all_eq_true.mp check) q hq)
  have proof : ∀ b ∈ blocks,
      let a := ba b; let d := bd b; let m := bm b
      let u := bu b 0; let v := bu b 1; let w := bu b 2
      let i := bi b; let j := bj b; let mode := bk b
      0 ≤ m ∧ (m = 0 → mode = 0) ∧ (mode = 0 → adj 684 i j = true) ∧
      u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 0 ∧
      v 0 + v 1 + v 2 + v 3 + v 4 + v 5 = 0 ∧
      w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 0 ∧
      ∀ x y : C, (x = y ∨ adj 684 x y = true) →
        ∀ k : C, (x = k ∨ adj a x k = true) → (y = k ∨ adj d y k = true) →
        let e := m * W x y k + u x + v y + w k
        0 ≤ e ∧ (e = 0 → good i j mode x y k) := by
    exact L2a_aux38
  let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
  let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
  let U := 2^32768-1
  let X (b : ℕ) := (U / (2^(2^b*2)-1)) * ((2^(2^b)-1) * 2^(2^b))
  let B (x y : C) := X (bitIndex (min x y) (max x y))
  let ban (v w : C) := ex fun x => ex fun y =>
    if x < y && adj 684 x y then ex fun r => ex fun s =>
      if r < s && x != r && x != s && y != r && y != s &&
          x != v && x != w && y != v && y != w &&
          r != v && r != w && s != v && s != w then B r s
      else 0
    else 0
  let covers (q : C → C) (a d : ℕ) :=
    L2a_aux18 a U (fun x y => U ^^^ B (q x) (q y)) &&&
    L2a_aux18 d U (fun x y => ban (q x) (q y))
  have covered : blocks.foldr (fun b l => (autos.foldr (fun q r =>
      covers q (ba b) (bd b) ||| r) 0) ||| l) 0 = U := by
    exact L2a_aux39.down
  classical
  let hbit (i : ℕ) := decide (∃ x y : C, x < y ∧ bitIndex x y = i ∧ Edge Q (p x) (p y))
  obtain ⟨z,hz,hb⟩ := L2a_aux11 15 hbit
  have hu : U.testBit z = true := by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hz
  have n : ∀ x y : C, x < y → bitIndex x y < 15 := by decide +kernel
  have ident : ∀ x y r s : C, x < y → r < s → bitIndex x y = bitIndex r s →
      x = r ∧ y = s := by decide +kernel
  have left (x y : C) (hxy : x < y) :
      (B x y).testBit z = true ↔ Edge Q (p x) (p y) := by
    unfold B
    rw [min_eq_left hxy.le,max_eq_right hxy.le]
    have e := L2a_aux13 z (bitIndex x y) hz (n x y hxy)
    change (X (bitIndex x y)).testBit z = _ at e
    rw [e,hb _ (n x y hxy)]
    unfold hbit
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨r,s,hrs,hind,he⟩
      obtain ⟨rfl,rfl⟩ := ident _ _ _ _ hrs hxy hind
      exact he
    exact fun he => ⟨x,y,hxy,rfl,he⟩
  have both (x y : C) (h : Edge Q (p x) (p y)) : (B x y).testBit z = true := by
    rcases lt_or_gt_of_ne (show x ≠ y from fun h' => h.1 (congrArg p h')) with he|he
    · exact (left x y he).mpr h
    rw [show B x y = B y x by unfold B; rw [min_comm x y,max_comm x y]]
    exact (left y x he).mpr (L2a_aux3 h)
  have right (v w : C) (he : Edge R (p v) (p w)) (h : (ban v w).testBit z = true) : False := by
    let K (x y r s : C) := if r < s && x != r && x != s && y != r && y != s &&
          x != v && x != w && y != v && y != w &&
          r != v && r != w && s != v && s != w then B r s else 0
    let Y (x y : C) := if x < y && adj 684 x y then ex fun r => ex (K x y r) else 0
    obtain ⟨x,hx⟩ := (L2a_aux8 (fun x => ex (Y x)) z).mp h
    obtain ⟨y,hy⟩ := (L2a_aux8 (Y x) z).mp hx
    unfold Y at hy
    split at hy
    case isFalse => simp at hy
    rename_i hh
    obtain ⟨r,hr⟩ := (L2a_aux8 (fun r => ex (K x y r)) z).mp hy
    obtain ⟨s,ht⟩ := (L2a_aux8 (K x y r) z).mp hr
    unfold K at ht
    split at ht
    case isFalse => simp at ht
    rename_i hd
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hh hd
    obtain ⟨h1,ha⟩ := hh
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2,xr⟩,xs⟩,yr⟩,ys⟩,xv⟩,xw⟩,yv⟩,yw⟩,rv⟩,rw'⟩,sv⟩,sw⟩ := hd
    have hep := (L2a_aux16 p hs x y).mpr ha
    have heq := (left _ _ h2).mp ht
    rcases lt_or_gt_of_ne (show v ≠ w from fun h' => he.1 (congrArg p h')) with e|e
    · have inj := L2a_aux10 h1 h2 e xr xs yr ys xv xw yv yw rv rw' sv sw
      exact com ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)).trans p,hep,heq,he⟩
    have inj := L2a_aux10 h1 h2 e xr xs yr ys xw xv yw yv rw' rv sw sv
    exact com ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)).trans p,hep,heq,L2a_aux3 he⟩
  have hc := hu
  rw [← covered] at hc
  obtain ⟨b,mem,hc⟩ := L2a_aux12 blocks
    (fun b => autos.foldr (fun q r => covers q (ba b) (bd b) ||| r) 0) hc
  let a := ba b
  let d := bd b
  let m := bm b
  let u := bu b 0
  let v := bu b 1
  let w := bu b 2
  let i := bi b
  let j := bj b
  let mode := bk b
  obtain ⟨r,hr,hc⟩ := L2a_aux12 autos (fun q => covers q a d) hc
  obtain ⟨inj,rf,ra,rw'⟩ := real r hr
  let q : Perm := Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj)
  have hold (x y : C) (hxy : x < y) :
      (Edge Q (p (q x)) (p (q y)) → adj a x y = true) ∧
      (Edge R (p (q x)) (p (q y)) → adj d x y = true) := by
    have hy : (L2a_aux18 a U (fun i j => U ^^^ B (q i) (q j)) &&&
      L2a_aux18 d U (fun i j => ban (q i) (q j))).testBit z = true := hc
    rw [Nat.testBit_and, Bool.and_eq_true] at hy
    have hA := L2a_aux19 _ _ _ _ hy.1 x y hxy
    have hD := L2a_aux19 _ _ _ _ hy.2 x y hxy
    change (if adj a x y then U else U ^^^ B (q x) (q y)).testBit z = true at hA
    change (if adj d x y then U else ban (q x) (q y)).testBit z = true at hD
    constructor
    · intro he
      by_contra hn
      rw [if_neg hn,Nat.testBit_xor,hu,both _ _ he] at hA
      contradiction
    intro he
    by_contra hn
    rw [if_neg hn] at hD
    exact right _ _ he hD
  have sym (b : ℕ) (x y : C) : adj b x y = adj b y x := by
    unfold adj; rw [min_comm x y,max_comm x y]; simp only [ne_comm]
  obtain ⟨hm,hz',he,hu',hv',hw',hp⟩ := proof _ mem
  refine ⟨q,rf,ra,rw',m,u,v,w,i,j,mode,hm,hz',he,by rw [Fin.sum_univ_six]; exact hu',
    by rw [Fin.sum_univ_six]; exact hv',by rw [Fin.sum_univ_six]; exact hw',?_⟩
  intro x y k e1 e2 e3
  apply hp x y e1 k
  · rcases e2 with h|h
    · exact Or.inl h
    right
    rcases lt_or_gt_of_ne (show x ≠ k from fun e => h.1 (congrArg (fun v => p (q v)) e)) with hl|hl
    · exact (hold _ _ hl).1 h
    rw [sym]; exact (hold _ _ hl).1 (L2a_aux3 h)
  rcases e3 with h|h
  · exact Or.inl h
  right
  rcases lt_or_gt_of_ne (show y ≠ k from fun e => h.1 (congrArg (fun v => p (q v)) e)) with hl|hl
  · exact (hold _ _ hl).2 h
  rw [sym]; exact (hold _ _ hl).2 (L2a_aux3 h)

def L2a_aux41 (a c t gw g mw pw : ℕ) : ℕ → Bool :=
  let adj (b : ℕ) (x y : C) :=
    decide (x ≠ y) && b.testBit (bitIndex (min x y) (max x y))
  let A := adj a
  let F := adj c
  let coord (n : ℕ) (i : ℕ) := (⟨((n >>> i) % 8) % 6,Nat.mod_lt _ (by decide)⟩ : C)
  let perm (n : ℕ) (i : C) := coord n (3*i.val)
  let get (n s i : ℕ) : ℤ := (((n >>> i) % (2^s) : ℕ) : ℤ) - ↑(2^(s-1) : ℕ)
  let W (x y z : C) := get g gw (gw * (6 * (x.val + y.val*(y.val+1)/2) + z.val))
  let val (x y z : C) := W (min x y) (max x y) z
  let ba (b : ℕ) := b % 32768
  let bd (b : ℕ) := (b >>> 15) % 32768
  let bi (b : ℕ) := coord b 30
  let bj (b : ℕ) := coord b 33
  let bm (b : ℕ) := ((((b >>> 36) % (2^mw)) + 1 : ℕ) : ℤ)
  let raw (b r s : ℕ) := get b pw (36+mw+pw*(r*5+s))
  let bu (b r : ℕ) (i : C) := if i = 5 then
      -(raw b r 0 + raw b r 1 + raw b r 2 + raw b r 3 + raw b r 4) else raw b r i.val
  let all (f : C → Bool) := f 0 && f 1 && f 2 && f 3 && f 4 && f 5
  let accepted (b : ℕ) :=
    let i := bi b
    let j := bj b
    decide (A i j = true ∨ (i = j ∧ t ≠ 0)) &&
      all fun x => all fun y =>
        if x = y ∨ F x y = true then
          all fun k =>
            if (x = k ∨ adj (ba b) x k = true) ∧ (y = k ∨ adj (bd b) y k = true) then
              let e := bm b * val x y k + bu b 0 x + bu b 1 y + bu b 2 k
              decide (0 ≤ e ∧ (e = 0 → (i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧
                (i = j → x ≠ y)))
            else true
        else true
  accepted

def L2a_aux42 (a c t len gw g mw pw : ℕ) : ℕ → Bool :=
  let adj (b : ℕ) (x y : C) :=
    decide (x ≠ y) && b.testBit (bitIndex (min x y) (max x y))
  let A := adj a
  let F := adj c
  let coord (n : ℕ) (i : ℕ) := (⟨((n >>> i) % 8) % 6,Nat.mod_lt _ (by decide)⟩ : C)
  let perm (n : ℕ) (i : C) := coord n (3*i.val)
  let get (n s i : ℕ) : ℤ := (((n >>> i) % (2^s) : ℕ) : ℤ) - ↑(2^(s-1) : ℕ)
  let price (d : ℕ) (x y z : C) := get g gw (gw * (126*d + 6*(x.val + y.val*(y.val+1)/2) + z.val))
  let score (d : ℕ) (x y z : C) := price d (min x y) (max x y) z
  let ba (b : ℕ) := b % 32768
  let bd (b : ℕ) := (b >>> 15) % 32768
  let bi (b : ℕ) := coord b 30
  let bj (b : ℕ) := coord b 33
  let last (b : ℕ) := (b >>> 36) % 4
  let base (d : ℕ) := 38 + (mw + 15*pw)*d
  let mult (d b : ℕ) := ((((b >>> base d) % (2^mw)) + 1 : ℕ) : ℤ)
  let num (d b r s : ℕ) := get b pw (base d+mw+pw*(r*5+s))
  let potential (d b r : ℕ) (i : C) :=
    let raw := num d
    if i = 5 then
      -(raw b r 0 + raw b r 1 + raw b r 2 + raw b r 3 + raw b r 4) else raw b r i.val
  let all (f : C → Bool) := f 0 && f 1 && f 2 && f 3 && f 4 && f 5
  let accepted (b d : ℕ) :=
    let val := score d
    let bm := mult d
    let bu := potential d
    let i := bi b
    let j := bj b
    decide (A i j = true ∨ (i = j ∧ t ≠ 0)) &&
      all fun x => all fun y =>
        if x = y ∨ F x y = true then
          all fun k =>
            if (x = k ∨ adj (ba b) x k = true) ∧ (y = k ∨ adj (bd b) y k = true) then
              let e := bm b * val x y k + bu b 0 x + bu b 1 y + bu b 2 k
              decide (0 ≤ e ∧ (d = last b → e = 0 → (i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧
                (i = j → x ≠ y)))
            else true
        else true
  fun b => decide (last b < len) && (List.range (last b + 1)).all (accepted b)

set_option synthInstance.maxSize 4096 in
def L2a_aux43 (gw g mw pw : ℕ) : ℕ → Bool :=
  let a := 5907
  let c := 5907
  let t := 0
  let active (b : ℕ) := b.testBit 36
  let adj (b : ℕ) (x y : C) :=
    decide (x ≠ y) && b.testBit (bitIndex (min x y) (max x y))
  let A := adj a
  let F := adj c
  let coord (n : ℕ) (i : ℕ) := (⟨((n >>> i) % 8) % 6,Nat.mod_lt _ (by decide)⟩ : C)
  let perm (n : ℕ) (i : C) := coord n (3*i.val)
  let get (n s i : ℕ) : ℤ := (((n >>> i) % (2^s) : ℕ) : ℤ) - ↑(2^(s-1) : ℕ)
  let W (x y z : C) := get g gw (gw * (6 * (x.val + y.val*(y.val+1)/2) + z.val))
  let val (x y z : C) := W (min x y) (max x y) z
  let ba (b : ℕ) := b % 32768
  let bd (b : ℕ) := (b >>> 15) % 32768
  let bi (b : ℕ) := coord b 30
  let bj (b : ℕ) := coord b 33
  let bm (b : ℕ) := ((((b >>> 37) % (2^mw)) + 1 : ℕ) : ℤ)
  let raw (b r s : ℕ) := get b pw (37+mw+pw*(r*5+s))
  let bu (b r : ℕ) (i : C) := if i = 5 then
      -(raw b r 0 + raw b r 1 + raw b r 2 + raw b r 3 + raw b r 4) else raw b r i.val
  let all (f : C → Bool) := f 0 && f 1 && f 2 && f 3 && f 4 && f 5
  let accepted (b : ℕ) :=
    let i := bi b
    let j := bj b
    decide (A i j = true ∨ (i = j ∧ t ≠ 0)) &&
      all fun x => all fun y =>
        if x = y ∨ F x y = true then
          all fun k =>
            if (x = k ∨ adj (ba b) x k = true) ∧ (y = k ∨ adj (bd b) y k = true) then
              let e := bm b * (val x y k + (if active b then 36 else -18)) + bu b 0 x + bu b 1 y + bu b 2 k
              decide ((active b = true → x ≠ y → (x = 0 ∨ x = 2) → (y = 0 ∨ y = 2) → k = 0 ∨ k = 2) ∧ 0 ≤ e ∧ (e = 0 → (i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧
                (i = j → x ≠ y)))
            else true
        else true
  accepted

theorem L2a_aux44 {P : PairTable} (hp : Doubly P) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (684 : ℕ).testBit (bitIndex i k) = true))
    {T : Cube} (ht : Admissible {Q | Doubly Q} T) (eq : xy T = P) :
  let adj (b : ℕ) (x y : C) :=
    decide (x ≠ y) && b.testBit (bitIndex (min x y) (max x y))
  let W (x y k : C) : ℤ :=
    if x = 5 ∨ y = 5 then 0
    else if x = y then
      if k = 5 then -8 else if k = x then 4 else if adj 684 x k then 0 else 2
    else if adj 684 x y then
      if k = 5 then -6 else if k = x ∨ k = y then 2
      else if adj 684 x k || adj 684 y k then 1 else 0
    else 0
  let f : C → C := ![4,5,1,3,2,0]
  let g : C → C := ![3,2,5,1,4,0]
  let s := ∑ x, ∑ y, ∑ z, (W x y z : ℝ) * T (p x) (p y) (p z)
  0 ≤ s ∧ (s = 0 →
    (∀ x z, 0 < T (p x) (p x) (p z) → W x x z ≠ 2) ∧
    yz T ≠ pmatrix (Equiv.refl C) ∧
    ∃ q : Perm, q 5 = p 5 ∧
      ((∀ i k, 0 < T (q 5) (q i) (q k) → i = 5 → k = 5) ∨
       ∃ F ∈ ([f,g] : List (C → C)), ∀ x y z, 0 < T (q x) (q y) (q z) →
        (x ≠ y ∨ x = 5) → z = F x)) := by
  intro adj W f g s
  obtain ⟨hn,-,hb,hd,hc⟩ := ht
  rw [eq] at hc
  change Doubly (xz T) at hb
  change Doubly (yz T) at hd
  obtain ⟨q,fix,aut,pres,m,u,v,w,i,j,mode,hm,hm0,edge,hu,hv,hw,hbnd⟩ := L2a_aux40 hc p hs
  let r := q.trans p
  let D (x y k : C) := T (r x) (r y) (r k)
  have he (x y : C) : Edge P (r x) (r y) ↔ adj 684 x y = true :=
    (L2a_aux16 p hs (q x) (q y)).trans (by change adj 684 (q x) (q y) = true ↔ _; rw [show adj 684 (q x) (q y) = adj 684 x y from aut x y])
  have xyD (x y : C) : ∑ k, D x y k = P (r x) (r y) := by
    rw [← eq]; exact r.sum_comp (T (r x) (r y))
  have tx (x : C) : ∑ y, ∑ k, D x y k = 1 := by
    simp_rw [xyD]; exact (r.sum_comp (P (r x))).trans (hp.2.1 _)
  have ty (y : C) : ∑ x, ∑ k, D x y k = 1 := by
    simp_rw [xyD]
    exact (r.sum_comp (fun t => P t (r y))).trans (hp.2.2 _)
  have tz (k : C) : ∑ x, ∑ y, D x y k = 1 := by
    have dd (x : C) : ∑ y, D x y k = xz T (r x) (r k) := r.sum_comp (fun t => T (r x) t (r k))
    simp_rw [dd]
    exact (r.sum_comp (fun t => xz T t (r k))).trans (hb.2.2 _)
  have bounds (x y z : C) (h : 0 < D x y z) :
      (x = y ∨ adj 684 x y = true) ∧ (x = z ∨ Edge (xz T) (r x) (r z)) ∧
      (y = z ∨ Edge (yz T) (r y) (r z)) := by
    have a : 0 < P (r x) (r y) := by
      rw [← eq]; exact h.trans_le (L2a_aux1 _ (hn (r x) (r y)) (r z))
    have b : 0 < xz T (r x) (r z) := h.trans_le (L2a_aux1 _ (fun y => hn (r x) y (r z)) (r y))
    have c : 0 < yz T (r y) (r z) := h.trans_le (L2a_aux1 _ (fun x => hn x (r y) (r z)) (r x))
    rw [← he]
    refine ⟨?_,?_,?_⟩
    · by_cases e : x = y
      · exact Or.inl e
      exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg a (hp.1 _ _)⟩
    · by_cases e : x = z
      · exact Or.inl e
      exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg b (hb.1 _ _)⟩
    by_cases e : y = z
    · exact Or.inl e
    exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg c (hd.1 _ _)⟩
  have non (x y z : C) (h : 0 < D x y z) : 0 ≤ m * W x y z + u x + v y + w z := by
    obtain ⟨a,b,c⟩ := bounds x y z h
    exact (hbnd x y z a b c).1
  have eqs : (∑ x, ∑ y, ∑ z, (W x y z : ℝ) * D x y z) = s := by
    let A (x y z : C) := (W x y z : ℝ) * T (p x) (p y) (p z)
    have e1 (x y : C) : ∑ z, (W x y z : ℝ) * D x y z = ∑ z, A (q x) (q y) z := by
      rw [← Equiv.sum_comp q (A (q x) (q y))]
      apply Finset.sum_congr rfl
      intro z _
      unfold A
      rw [show W (q x) (q y) (q z) = W x y z from pres x y z]
      rfl
    have e2 (x : C) : (∑ y, ∑ z, A (q x) (q y) z) = ∑ y, ∑ z, A (q x) y z :=
      Equiv.sum_comp q (fun y => ∑ z, A (q x) y z)
    simp_rw [e1,e2]
    exact Equiv.sum_comp q (fun x => ∑ y, ∑ z, A x y z)
  have dh := L2a_aux14 D (fun x y z => hn _ _ _) tx ty tz W m u v w hu hv hw non
  dsimp only at dh
  rw [eqs] at dh
  have eh (hh : (m : ℝ) * s = 0) (x y z : C) (pos : 0 < D x y z) :=
    (hbnd x y z (bounds _ _ _ pos).1 (bounds _ _ _ pos).2.1
      (bounds _ _ _ pos).2.2).2 (dh.2 hh x y z pos)
  have live (hh : (m : ℝ) * s = 0) : mode ≠ 0 := by
    intro hm'
    have h0 := (he _ _).mpr (edge hm')
    have get (x y : C) (hxy : 0 < P (r x) (r y)) :
        ¬ (x = i ∧ y = j ∨ x = j ∧ y = i) := by
      rw [← xyD] at hxy
      obtain ⟨z,-,hp'⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun z _ => show 0 ≤ D x y z from hn _ _ _)).mp hxy
      have hg := eh hh x y z hp'
      simp only [if_pos hm'] at hg
      exact hg
    rcases L2a_aux4 h0 with e|e
    · exact get i j e (Or.inl ⟨rfl,rfl⟩)
    exact get j i e (Or.inr ⟨rfl,rfl⟩)
  have pos : 0 < m := by
    rcases hm.eq_or_lt with e|e
    · exact (live (by rw [← e,Int.cast_zero,zero_mul]) (hm0 e.symm)).elim
    exact e
  refine ⟨(mul_nonneg_iff_of_pos_left (Int.cast_pos.mpr pos : (0 : ℝ) < m)).mp dh.1, ?_⟩
  intro hz
  have hh : (m : ℝ) * s = 0 := by rw [hz,mul_zero]
  have hl := live hh
  have rule (x y z : C) (hx : 0 < D x y z) :=
    eh hh x y z hx
  refine ⟨?_,?_,r,show p (q 5) = p 5 by rw [fix],?_⟩
  · intro x z hx
    obtain ⟨x,rfl⟩ := q.surjective x
    obtain ⟨z,rfl⟩ := q.surjective z
    have hg := rule x x z hx
    simp only [if_neg hl] at hg
    rw [show W (q x) (q x) (q z) = W x x z from pres x x z]
    simpa [W,adj] using hg.1 trivial
  · intro hid
    have h1 : 0 < ∑ x, D x 0 0 := by
      rw [show ∑ x, D x 0 0 = yz T (r 0) (r 0) from r.sum_comp (fun x => T x (r 0) (r 0)),hid]
      simp [pmatrix]
    obtain ⟨x,-,hx⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun x _ => show 0 ≤ D x 0 0 from hn _ _ _)).mp h1
    have hg := rule x 0 0 hx
    simp only [if_neg hl] at hg
    exact hg.2.1 ⟨trivial,trivial⟩
  by_cases h1 : mode = 1
  · left
    intro y k hk _
    have hg := rule 5 y k hk
    simp only [if_neg hl] at hg
    have hh' := hg.2.2
    rw [if_pos h1] at hh'
    exact hh' trivial
  right
  refine ⟨if mode = 2 then f else g,by split <;> simp,?_⟩
  intro x y z hx hy
  have hg := rule x y z hx
  simp only [if_neg hl] at hg
  have hh' := hg.2.2
  rw [if_neg h1] at hh'
  by_cases h2 : mode = 2 <;> simpa [h2,f,g] using hh' hy

theorem L2a_aux45 {T : Cube} (ht : Admissible {Q | Doubly Q} T) (r : Perm)
    (F : C → C) (hF : F ∈ (![4,5,1,3,2,0] :: ![3,2,5,1,4,0] :: [] : List (C → C)))
    (hf : ∀ x y z, 0 < T (r x) (r y) (r z) → z = F x) :
    ∃ p ∈ fivePerms, xz T = pmatrix p := by
  classical
  have prop : Function.Injective F ∧ ∃ d : C → C, Function.Injective d ∧
      ∀ i j : C, i < j → ((F (d i) = d j ∨ F (d j) = d i) ↔
        (684 : ℕ).testBit (bitIndex i j) = true) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hF
    rcases hF with rfl|rfl
    · refine ⟨?_, ![0,1,2,4,5,3], ?_, ?_⟩ <;> first | (unfold Function.Injective; decide +kernel) | decide +kernel
    refine ⟨?_, ![0,1,2,5,3,4], ?_, ?_⟩ <;> first | (unfold Function.Injective; decide +kernel) | decide +kernel
  obtain ⟨hin,d,hd,he⟩ := prop
  let p := (r.symm.trans (Equiv.ofBijective F (Finite.injective_iff_bijective.mp hin))).trans r
  let q := (Equiv.ofBijective d (Finite.injective_iff_bijective.mp hd)).trans r
  have pr (x : C) : p (r x) = r (F x) := by
    change r (F (r.symm (r x))) = _
    rw [r.symm_apply_apply]
  have qr (i : C) : q i = r (d i) := rfl
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,?_⟩,?_⟩
  · intro i j hij
    rw [← he i j hij]
    have hne := q.injective.ne hij.ne
    unfold Edge pmatrix
    rw [and_iff_right hne,qr,qr,pr,pr]
    simp only [r.injective.eq_iff]
    by_cases h1 : F (d i) = d j <;> by_cases h2 : F (d j) = d i <;> norm_num [h1,h2]
  have hq : Doubly (xz T) := ht.2.2.1
  have only (x z : C) (hz : z ≠ p x) : ¬ 0 < xz T x z := by
    intro h
    obtain ⟨y,-,hy⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun y _ => ht.1 x y z)).mp h
    obtain ⟨i,rfl⟩ := r.surjective x
    obtain ⟨j,rfl⟩ := r.surjective y
    obtain ⟨k,rfl⟩ := r.surjective z
    exact hz ((congrArg r (hf i j k hy)).trans (pr i).symm)
  funext x z
  unfold pmatrix
  split
  · next h =>
      subst z
      exact L2a_aux2 hq _ _ (fun z hz => only x z hz)
  next h => exact le_antisymm (not_lt.mp (only x z (Ne.symm h))) (hq.1 _ _)

theorem L2a_aux46 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) (hs : Shape P 684) :
    (∀ l, 0 < m.w l → yz (m.t l) ≠ pmatrix (Equiv.refl C)) ∧
    ∃ J : Finset Slot, 1 / 2 ≤ ∑ l ∈ J, m.w l ∧
      ∀ l ∈ J, ∃ p ∈ fivePerms, xz (m.t l) = pmatrix p := by
  classical
  obtain ⟨p,hs⟩ := hs
  let adj (b : ℕ) (x y : C) :=
    decide (x ≠ y) && b.testBit (bitIndex (min x y) (max x y))
  let W (x y k : C) : ℤ :=
    if x = 5 ∨ y = 5 then 0
    else if x = y then
      if k = 5 then -8 else if k = x then 4 else if adj 684 x k then 0 else 2
    else if adj 684 x y then
      if k = 5 then -6 else if k = x ∨ k = y then 2
      else if adj 684 x k || adj 684 y k then 1 else 0
    else 0
  have zero : ∀ x y, ∑ z, W x y z = 0 := by
    simp only [Fin.sum_univ_six]
    decide +kernel
  have data (l : Slot) (hl : 0 < m.w l) :=
    L2a_aux44 hp p hs (h.2.2.1 l hl).1 (h.2.2.1 l hl).2
  have ev := L2a_aux15 h p W zero (fun l hl => (data l hl).1)
  have keep (l : Slot) (hl : 0 < m.w l) := (data l hl).2 (ev l hl)
  have no (x : C) (hx : x ≠ p 5) : ¬ 0 < P x x := by
    obtain ⟨i,rfl⟩ := p.surjective x
    have allx : ∀ i : C, i ≠ 5 → ∃ z, W i i z = 2 := by decide +kernel
    obtain ⟨k,hk⟩ := allx i (fun he => hx (congrArg p he))
    intro hi
    obtain ⟨l,hl,hpos⟩ := L2a_aux5 h hi (p k)
    exact (keep l hl).1 i k hpos hk
  have one : P (p 5) (p 5) = 1 := by
    apply L2a_aux2 hp
    intro z hz hz'
    obtain ⟨v,rfl⟩ := p.surjective z
    have adj' := (L2a_aux16 p hs _ _).mp ⟨Ne.symm hz,add_pos_of_pos_of_nonneg hz' (hp.1 _ _)⟩
    exact (by decide +kernel : ∀ v : C, adj 684 5 v ≠ true) v adj'
  let good (l : Slot) := 0 < m.w l ∧ ∃ k, k ≠ p 5 ∧ 0 < m.t l (p 5) (p 5) k
  let J := Finset.univ.filter good
  refine ⟨fun l hl => (keep l hl).2.1,J,?_,?_⟩
  · have positive (l : Slot) (_ : l ∈ Finset.univ) :
        m.w l - m.w l * m.t l (p 5) (p 5) (p 5) ≤ if good l then m.w l else 0 := by
      rcases (h.1 l).eq_or_lt with hl|hl
      · split <;> rw [← hl, zero_mul, sub_zero]
      obtain ⟨ht,he⟩ := h.2.2.1 l hl
      split
      · exact sub_le_self _ (mul_nonneg hl.le (ht.1 _ _ _))
      next hbad =>
        have eq : m.t l (p 5) (p 5) (p 5) = 1 := by
          have h1 : ∑ k, m.t l (p 5) (p 5) k = 1 := by
            change xy (m.t l) _ _ = _
            rw [he,one]
          rw [Finset.sum_eq_single_of_mem (p 5) (Finset.mem_univ _) (fun k _ hk =>
            le_antisymm (not_lt.mp (fun hh => hbad ⟨hl,k,hk,hh⟩)) (ht.1 _ _ _))] at h1
          exact h1
        rw [eq, mul_one,sub_self]
    have hh := Finset.sum_le_sum positive
    rw [Finset.sum_sub_distrib,h.2.1,h.2.2.2,one,← Finset.sum_filter] at hh
    exact le_trans (by norm_num : (1:ℝ)/2 ≤ 1 - 1/6) hh
  intro l hl
  obtain ⟨hl',k,hk,hpos⟩ := (Finset.mem_filter.mp hl).2
  obtain ⟨r,hr,rule⟩ := (keep l hl').2.2
  rcases rule with still|moves
  · obtain ⟨i,rfl⟩ := r.surjective k
    rw [← hr] at hpos
    exact (hk ((congrArg r (still 5 i hpos rfl)).trans hr)).elim
  obtain ⟨F,hF,hper⟩ := moves
  obtain ⟨ht,he⟩ := h.2.2.1 l hl'
  apply L2a_aux45 ht r F hF
  intro x y z hz
  apply hper _ _ _ hz
  by_cases hx : x = y
  · subst y
    right
    by_contra hn
    apply no (r x) (by rw [← hr]; exact r.injective.ne hn)
    rw [← he]
    exact hz.trans_le (L2a_aux1 _ (ht.1 _ _) _)
  exact Or.inl hx

theorem L2a_aux47 (P : PairTable) (p : Perm) :
    ∃ z : ℕ, z < 32768 ∧ ∀ x y : C, x < y →
      (Edge P (p x) (p y) ↔ z.testBit (bitIndex x y) = true) := by
  classical
  let flag (i : ℕ) := decide (∃ x y : C, x < y ∧ bitIndex x y = i ∧ Edge P (p x) (p y))
  obtain ⟨z,hz,hb⟩ := L2a_aux11 15 flag
  have n : ∀ x y : C, x < y → bitIndex x y < 15 := by decide +kernel
  have uniq : ∀ x y r s : C, x < y → r < s → bitIndex x y = bitIndex r s →
      x = r ∧ y = s := by decide +kernel
  refine ⟨z,hz,?_⟩
  intro x y hxy
  rw [hb _ (n _ _ hxy)]
  unfold flag
  rw [decide_eq_true_eq]
  refine ⟨fun he => ⟨x,y,hxy,rfl,he⟩,?_⟩
  rintro ⟨r,s,hrs,he,hh⟩
  obtain ⟨rfl,rfl⟩ := uniq _ _ _ _ hrs hxy he
  exact hh

theorem L2a_aux48 (P : PairTable) :
  let masks : List ℕ := [0,1,3,7,15,31,35,36,37,39,44,45,47,60,61,63,102,103,106,107,110,111,120,121,122,123,126,127,238,239,246,247,254,255,510,511,615,616,617,619,623,632,633,635,639,655,656,657,659,662,663,671,684,685,687,691,692,693,694,695,700,701,703,750,751,758,759,760,761,762,763,766,767,920,921,922,923,926,927,954,955,956,957,958,959,1022,1023,1743,1749,1751,1759,1775,1780,1781,1783,1788,1789,1791,1880,1881,1883,1884,1885,1887,1915,1916,1917,1919,2012,2013,2014,2015,2046,2047,4060,4061,4063,4095,5871,5872,5873,5875,5879,5887,5905,5907,5911,5919,5941,5943,5948,5949,5950,5951,6007,6010,6011,6014,6015,6142,6143,6654,6655,7071,7100,7101,7103,7166,7167,8157,8159,8191,15870,15871,16383,32767]
  ∃ a ∈ masks, Shape P a := by
  intro masks
  let changes : List (C → C) := [![0,2,3,4,5,1],
    ![1,0,2,3,4,5],
    ![0,1,2,3,5,4],
    ![0,1,2,4,3,5],
    ![0,3,1,2,5,4],
    ![0,2,1,4,3,5],
    ![0,1,3,2,4,5],
    ![0,2,1,3,5,4],
    ![1,0,3,2,5,4],
    ![5,4,2,0,3,1],
    ![1,2,0,4,5,3],
    ![0,3,4,2,1,5],
    ![0,1,3,2,5,4],
    ![1,0,2,4,3,5],
    ![2,3,0,1,5,4],
    ![0,2,1,3,4,5],
    ![3,4,5,0,1,2]]
  let U := 2^32768-1
  let X (b : ℕ) := (U / (2^(2^b*2)-1)) * ((2^(2^b)-1) * 2^(2^b))
  let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
  let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
  let Y (q : C → C) (x y : C) := X (bitIndex (min (q x) (q y)) (max (q x) (q y)))
  let same (q : C → C) (i : ℕ) (r s : C) :=
    if r < s && i < bitIndex r s then U ^^^ (X (bitIndex r s) ^^^ Y q r s) else U
  let lower (q : C → C) (x y : C) :=
    if x < y then X (bitIndex x y) &&& (U ^^^ Y q x y) &&&
      (al fun r => al (same q (bitIndex x y) r)) else 0
  let test (q : C → C) := ex fun x => ex (lower q x)
  have valid : changes.all (fun q => decide (∀ i j, q i = q j → i = j)) = true := by
    decide +kernel
  have all : (masks.foldr (fun a r => (2^a) ||| r) 0 |||
      changes.foldr (fun q r => test q ||| r) 0) = U := by decide +kernel
  classical
  have has : ∃ z : ℕ, z < 32768 ∧ Shape P z := by
    obtain ⟨z,hz,ht⟩ := L2a_aux47 P (Equiv.refl C)
    exact ⟨z,hz,Equiv.refl C,ht⟩
  let z := Nat.find has
  obtain ⟨hz,p,he⟩ := Nat.find_spec has
  change z < 32768 at hz
  change ∀ x y : C, x < y → (Edge P (p x) (p y) ↔ z.testBit (bitIndex x y) = true) at he
  have hu : U.testBit z = true := by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hz
  have hac := hu
  rw [← all,Nat.testBit_or,Bool.or_eq_true] at hac
  rcases hac with h|h
  · obtain ⟨i,hi,hit⟩ := L2a_aux12 masks (fun a => 2^a) h
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at hit
    exact ⟨z,hit ▸ hi,p,he⟩
  obtain ⟨q,hq,hh⟩ := L2a_aux12 changes test h
  have inj : Function.Injective q := by
    intro i j; exact of_decide_eq_true ((List.all_eq_true.mp valid) q hq) i j
  let r := (Equiv.ofBijective q (Finite.injective_iff_bijective.mp inj)).trans p
  obtain ⟨w,hw,ew⟩ := L2a_aux47 P r
  have n : ∀ x y : C, x < y → bitIndex x y < 15 := by decide +kernel
  have rx (x y : C) (hxy : x < y) :
      (X (bitIndex x y)).testBit z = z.testBit (bitIndex x y) := L2a_aux13 z _ hz (n _ _ hxy)
  have ry (x y : C) (hxy : x < y) :
      (Y q x y).testBit z = w.testBit (bitIndex x y) := by
    unfold Y
    rw [Bool.eq_iff_iff,← ew x y hxy]
    change _ ↔ Edge P (p (q x)) (p (q y))
    rcases lt_or_gt_of_ne (inj.ne hxy.ne) with h|h
    · rw [min_eq_left h.le,max_eq_right h.le,rx _ _ h,he _ _ h]
    rw [min_eq_right h.le,max_eq_left h.le,rx _ _ h,← he _ _ h]
    exact ⟨L2a_aux3,L2a_aux3⟩
  obtain ⟨x,hx⟩ := (L2a_aux8 (fun x => ex (lower q x)) z).mp hh
  obtain ⟨y,hy⟩ := (L2a_aux8 (lower q x) z).mp hx
  unfold lower at hy
  split at hy
  case isFalse => simp at hy
  rename_i hxy
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,rx _ _ hxy,
    Nat.testBit_xor,hu,ry _ _ hxy,Bool.true_xor,Bool.not_eq_true'] at hy
  obtain ⟨⟨h1,h2⟩,hs⟩ := hy
  exfalso
  apply (not_lt.mpr (Nat.find_min' has (show w < 32768 ∧ Shape P w from ⟨hw,r,ew⟩)))
  apply Nat.lt_of_testBit _ h2 h1
  intro j hj
  by_cases hj' : j < 15
  · have existsPair : ∀ i : Fin 15, ∃ x y : C, x < y ∧ bitIndex x y = i.val := by decide +kernel
    obtain ⟨a,b,hab,heq⟩ := existsPair ⟨j,hj'⟩
    change bitIndex a b = j at heq
    subst j
    have h3 := (L2a_aux9 (fun a => al (same q (bitIndex x y) a)) z).mp hs a
    have h4 := (L2a_aux9 (same q (bitIndex x y) a) z).mp h3 b
    unfold same at h4
    rw [if_pos (by simp [hab,hj]), Nat.testBit_xor, hu, Bool.true_xor,
      Nat.testBit_xor, rx _ _ hab, ry _ _ hab] at h4
    revert h4
    cases (z.testBit (bitIndex a b)) <;> cases (w.testBit (bitIndex a b)) <;> decide
  have hpow : 32768 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 15 ≤ j)
  rw [Nat.testBit_lt_two_pow (hw.trans_le hpow),Nat.testBit_lt_two_pow (hz.trans_le hpow)]

theorem L2a_aux49 {P Q R : PairTable} (p : Perm) (A : C → C → Bool)
    (low : ∀ i j, A i j = true → Edge P (p i) (p j)) (com : Compatible P Q R)
    (fits : ∀ x y, 0 < P (p x) (p y) → ∃ z,
        (x = z ∨ Edge Q (p x) (p z)) ∧ (y = z ∨ Edge R (p y) (p z))) :
  let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
  let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
  let U := 2^32768-1
  let X (b : ℕ) := (U / (2^(2^b*2)-1)) * ((2^(2^b)-1) * 2^(2^b))
  let B (x y : C) := X (bitIndex (min x y) (max x y))
  let ban (v w : C) := ex fun x => ex fun y =>
    if x < y && A x y then ex fun r => ex fun s =>
      if r < s && x != r && x != s && y != r && y != s &&
          x != v && x != w && y != v && y != w &&
          r != v && r != w && s != v && s != w then B r s
      else 0
    else 0

  let one (x y k : C) := (if x = k then U else B x k) &&&
    (if y = k then U else U ^^^ ban y k)
  let ok := al fun x => al fun y =>
    if x < y && A x y then ex (one x y) ||| ex (one y x) else U
  ∃ z, U.testBit z = true ∧ ok.testBit z = true ∧
    (∀ x y, Edge Q (p x) (p y) → (B x y).testBit z = true) ∧
    (∀ x y, Edge R (p x) (p y) → (ban x y).testBit z = true → False) := by
  intro ex al U X B ban one ok
  classical
  let hbit (i : ℕ) := decide (∃ x y : C, x < y ∧ bitIndex x y = i ∧ Edge Q (p x) (p y))
  obtain ⟨z,hz,hb⟩ := L2a_aux11 15 hbit
  have hu : U.testBit z = true := by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hz
  have n : ∀ x y : C, x < y → bitIndex x y < 15 := by decide +kernel
  have ident : ∀ x y r s : C, x < y → r < s → bitIndex x y = bitIndex r s →
      x = r ∧ y = s := by decide +kernel
  have left (x y : C) (hxy : x < y) :
      (B x y).testBit z = true ↔ Edge Q (p x) (p y) := by
    unfold B
    rw [min_eq_left hxy.le,max_eq_right hxy.le]
    have e := L2a_aux13 z (bitIndex x y) hz (n x y hxy)
    change (X (bitIndex x y)).testBit z = _ at e
    rw [e,hb _ (n x y hxy)]
    unfold hbit
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨r,s,hrs,hind,he⟩
      obtain ⟨rfl,rfl⟩ := ident _ _ _ _ hrs hxy hind
      exact he
    exact fun he => ⟨x,y,hxy,rfl,he⟩
  have both (x y : C) (h : Edge Q (p x) (p y)) : (B x y).testBit z = true := by
    rcases lt_or_gt_of_ne (show x ≠ y from fun h' => h.1 (congrArg p h')) with he|he
    · exact (left x y he).mpr h
    rw [show B x y = B y x by unfold B; rw [min_comm x y,max_comm x y]]
    exact (left y x he).mpr (L2a_aux3 h)
  have right (v w : C) (he : Edge R (p v) (p w)) (h : (ban v w).testBit z = true) : False := by
    let K (x y r s : C) := if r < s && x != r && x != s && y != r && y != s &&
          x != v && x != w && y != v && y != w &&
          r != v && r != w && s != v && s != w then B r s else 0
    let Y (x y : C) := if x < y && A x y then ex fun r => ex (K x y r) else 0
    obtain ⟨x,hx⟩ := (L2a_aux8 (fun x => ex (Y x)) z).mp h
    obtain ⟨y,hy⟩ := (L2a_aux8 (Y x) z).mp hx
    unfold Y at hy
    split at hy
    case isFalse => simp at hy
    rename_i hh
    obtain ⟨r,hr⟩ := (L2a_aux8 (fun r => ex (K x y r)) z).mp hy
    obtain ⟨s,ht⟩ := (L2a_aux8 (K x y r) z).mp hr
    unfold K at ht
    split at ht
    case isFalse => simp at ht
    rename_i hd
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hh hd
    obtain ⟨h1,ha⟩ := hh
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2,xr⟩,xs⟩,yr⟩,ys⟩,xv⟩,xw⟩,yv⟩,yw⟩,rv⟩,rw'⟩,sv⟩,sw⟩ := hd
    have hep := low x y ha
    have heq := (left _ _ h2).mp ht
    rcases lt_or_gt_of_ne (show v ≠ w from fun h' => he.1 (congrArg p h')) with e|e
    · have inj := L2a_aux10 h1 h2 e xr xs yr ys xv xw yv yw rv rw' sv sw
      exact com ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)).trans p,hep,heq,he⟩
    have inj := L2a_aux10 h1 h2 e xr xs yr ys xw xv yw yv rw' rv sw sv
    exact com ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)).trans p,hep,heq,L2a_aux3 he⟩
  have accept (x y : C) (h : 0 < P (p x) (p y)) : (ex (one x y)).testBit z = true := by
    obtain ⟨k,h1,h2⟩ := fits x y h
    apply (L2a_aux8 (one x y) z).mpr
    refine ⟨k,?_⟩
    unfold one
    rw [Nat.testBit_and,Bool.and_eq_true]
    constructor
    · split
      · exact hu
      next he => exact both _ _ (h1.resolve_left he)
    split
    · exact hu
    next he =>
      rw [Nat.testBit_xor,hu,Bool.true_xor,Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (right _ _ (h2.resolve_left he))
  refine ⟨z,hu,?_,both,right⟩
  let op (x y : C) := if x < y && A x y then ex (one x y) ||| ex (one y x) else U
  apply (L2a_aux9 (fun x => al (op x)) z).mpr
  intro x
  apply (L2a_aux9 (op x) z).mpr
  intro y
  unfold op
  split
  · rename_i h
    rw [Nat.testBit_or,Bool.or_eq_true]
    exact (L2a_aux4 (low x y (by simp only [Bool.and_eq_true] at h; exact h.2))).imp (accept x y) (accept y x)
  exact hu

theorem L2a_aux50 {P : PairTable} {m : Mix}
    (hp : Doubly P) (h : Fits {Q | Doubly Q} P m)
    (p : Perm) (W : C → C → C → ℤ) (zero : ∀ x y, ∑ z, W x y z = 0)
    (rule : ∀ Q R : PairTable, Compatible P Q R →
      (∀ x y, 0 < P (p x) (p y) → ∃ z,
        (x = z ∨ Edge Q (p x) (p z)) ∧ (y = z ∨ Edge R (p y) (p z))) →
      ∃ q : Perm, (∀ x y z, W (q x) (q y) (q z) = W x y z) ∧
        ∃ (n : ℤ) (u v w : C → ℤ) (i j : C),
          0 < n ∧ (∑ x, u x) = 0 ∧ (∑ x, v x) = 0 ∧ (∑ x, w x) = 0 ∧
          (0 < P (p (q i)) (p (q j)) ∨ 0 < P (p (q j)) (p (q i))) ∧
          ∀ x y z, (x = y ∨ Edge P (p (q x)) (p (q y))) →
            (x = z ∨ Edge Q (p (q x)) (p (q z))) →
            (y = z ∨ Edge R (p (q y)) (p (q z))) →
            let e := n * W x y z + u x + v y + w z
            0 ≤ e ∧ (e = 0 → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i))) :
    False := by
  let F (l : Slot) := ∑ x, ∑ y, ∑ z, (W x y z : ℝ) * m.t l (p x) (p y) (p z)
  have strict (l : Slot) (hl : 0 < m.w l) : 0 < F l := by
    obtain ⟨⟨hn,-,hb,hd,hc⟩,eq⟩ := h.2.2.1 l hl
    let T := m.t l
    rw [eq] at hc
    change Doubly (xz T) at hb
    change Doubly (yz T) at hd
    have possible (x y : C) (hxy : 0 < P (p x) (p y)) :
        ∃ z, (x = z ∨ Edge (xz T) (p x) (p z)) ∧ (y = z ∨ Edge (yz T) (p y) (p z)) := by
      rw [← eq] at hxy
      obtain ⟨t,-,ht⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun t _ => hn (p x) (p y) t)).mp hxy
      obtain ⟨z,rfl⟩ := p.surjective t
      have b : 0 < xz T (p x) (p z) := ht.trans_le (L2a_aux1 _ (fun y => hn (p x) y (p z)) (p y))
      have c : 0 < yz T (p y) (p z) := ht.trans_le (L2a_aux1 _ (fun x => hn x (p y) (p z)) (p x))
      refine ⟨z,?_,?_⟩
      · by_cases e : x = z
        · exact Or.inl e
        exact Or.inr ⟨p.injective.ne e,add_pos_of_pos_of_nonneg b (hb.1 _ _)⟩
      by_cases e : y = z
      · exact Or.inl e
      exact Or.inr ⟨p.injective.ne e,add_pos_of_pos_of_nonneg c (hd.1 _ _)⟩
    obtain ⟨q,pres,n,u,v,w,i,j,hn',hu,hv,hw,live,hbnd⟩ := rule _ _ hc possible
    let r := q.trans p
    let D (x y k : C) := T (r x) (r y) (r k)
    have xyD (x y : C) : ∑ k, D x y k = P (r x) (r y) := by
      rw [← eq]; exact r.sum_comp (T (r x) (r y))
    have tx (x : C) : ∑ y, ∑ k, D x y k = 1 := by
      simp_rw [xyD]; exact (r.sum_comp (P (r x))).trans (hp.2.1 _)
    have ty (y : C) : ∑ x, ∑ k, D x y k = 1 := by
      simp_rw [xyD]
      exact (r.sum_comp (fun t => P t (r y))).trans (hp.2.2 _)
    have tz (k : C) : ∑ x, ∑ y, D x y k = 1 := by
      have dd (x : C) : ∑ y, D x y k = xz T (r x) (r k) := r.sum_comp (fun t => T (r x) t (r k))
      simp_rw [dd]
      exact (r.sum_comp (fun t => xz T t (r k))).trans (hb.2.2 _)
    have bounds (x y z : C) (h : 0 < D x y z) :
        (x = y ∨ Edge P (r x) (r y)) ∧ (x = z ∨ Edge (xz T) (r x) (r z)) ∧
        (y = z ∨ Edge (yz T) (r y) (r z)) := by
      have a : 0 < P (r x) (r y) := by
        rw [← eq]; exact h.trans_le (L2a_aux1 _ (hn (r x) (r y)) (r z))
      have b : 0 < xz T (r x) (r z) := h.trans_le (L2a_aux1 _ (fun y => hn (r x) y (r z)) (r y))
      have c : 0 < yz T (r y) (r z) := h.trans_le (L2a_aux1 _ (fun x => hn x (r y) (r z)) (r x))
      refine ⟨?_,?_,?_⟩
      · by_cases e : x = y
        · exact Or.inl e
        exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg a (hp.1 _ _)⟩
      · by_cases e : x = z
        · exact Or.inl e
        exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg b (hb.1 _ _)⟩
      by_cases e : y = z
      · exact Or.inl e
      exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg c (hd.1 _ _)⟩
    have non (x y z : C) (h : 0 < D x y z) : 0 ≤ n * W x y z + u x + v y + w z := by
      obtain ⟨a,b,c⟩ := bounds x y z h
      exact (hbnd x y z a b c).1
    have eqs : (∑ x, ∑ y, ∑ z, (W x y z : ℝ) * D x y z) = F l := by
      let A (x y z : C) := (W x y z : ℝ) * T (p x) (p y) (p z)
      have e1 (x y : C) : ∑ z, (W x y z : ℝ) * D x y z = ∑ z, A (q x) (q y) z := by
        rw [← Equiv.sum_comp q (A (q x) (q y))]
        apply Finset.sum_congr rfl
        intro z _
        unfold A
        rw [show W (q x) (q y) (q z) = W x y z from pres x y z]
        rfl
      have e2 (x : C) : (∑ y, ∑ z, A (q x) (q y) z) = ∑ y, ∑ z, A (q x) y z :=
        Equiv.sum_comp q (fun y => ∑ z, A (q x) y z)
      simp_rw [e1,e2]
      exact Equiv.sum_comp q (fun x => ∑ y, ∑ z, A x y z)
    have dh := L2a_aux14 D (fun x y z => hn _ _ _) tx ty tz W n u v w hu hv hw non
    dsimp only at dh
    rw [eqs] at dh
    apply (mul_pos_iff_of_pos_left (Int.cast_pos.mpr hn' : (0 : ℝ) < n)).mp
    refine lt_of_le_of_ne dh.1 ?_
    intro hh
    have get (x y : C) (hxy : 0 < P (r x) (r y)) :
        ¬ (x = i ∧ y = j ∨ x = j ∧ y = i) := by
      rw [← xyD] at hxy
      obtain ⟨z,-,pos⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun z _ => show 0 ≤ D x y z from hn _ _ _)).mp hxy
      obtain ⟨a,b,c⟩ := bounds _ _ _ pos
      exact (hbnd x y z a b c).2 (dh.2 hh.symm x y z pos)
    rcases live with e|e
    · exact get i j e (Or.inl ⟨rfl,rfl⟩)
    exact get j i e (Or.inr ⟨rfl,rfl⟩)
  have ev := L2a_aux15 h p W zero (fun l hl => (strict l hl).le)
  have pos : 0 < ∑ l, m.w l := by rw [h.2.1]; norm_num
  obtain ⟨l,-,hl⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => h.1 i)).mp pos
  exact (strict l hl).ne' (ev l hl)

set_option maxHeartbeats 250000 in
theorem L2a_aux51 (a c t gw g mw pw : ℕ) (group blocks : List ℕ) :
  let adj (b : ℕ) (x y : C) :=
    decide (x ≠ y) && b.testBit (bitIndex (min x y) (max x y))
  let A := adj a
  let F := adj c
  let coord (n : ℕ) (i : ℕ) := (⟨((n >>> i) % 8) % 6,Nat.mod_lt _ (by decide)⟩ : C)
  let perm (n : ℕ) (i : C) := coord n (3*i.val)
  let get (n s i : ℕ) : ℤ := (((n >>> i) % (2^s) : ℕ) : ℤ) - ↑(2^(s-1) : ℕ)
  let W (x y z : C) := get g gw (gw * (6 * (x.val + y.val*(y.val+1)/2) + z.val))
  let val (x y z : C) := W (min x y) (max x y) z
  let ba (b : ℕ) := b % 32768
  let bd (b : ℕ) := (b >>> 15) % 32768
  let bi (b : ℕ) := coord b 30
  let bj (b : ℕ) := coord b 33
  let bm (b : ℕ) := ((((b >>> 36) % (2^mw)) + 1 : ℕ) : ℤ)
  let raw (b r s : ℕ) := get b pw (36+mw+pw*(r*5+s))
  let bu (b r : ℕ) (i : C) := if i = 5 then
      -(raw b r 0 + raw b r 1 + raw b r 2 + raw b r 3 + raw b r 4) else raw b r i.val
  let all (f : C → Bool) := f 0 && f 1 && f 2 && f 3 && f 4 && f 5
  let valid (n : ℕ) :=
    let q := perm n
    all fun x => all fun y =>
      decide (q x = q y → x = y) &&
      decide (A (q x) (q y) = A x y ∧ F (q x) (q y) = F x y) &&
      (if x ≤ y then all fun z => decide (val (q x) (q y) (q z) = val x y z) else true)
  let accepted (b : ℕ) :=
    let i := bi b
    let j := bj b
    decide (A i j = true ∨ (i = j ∧ t ≠ 0)) &&
      all fun x => all fun y =>
        if x = y ∨ F x y = true then
          all fun k =>
            if (x = k ∨ adj (ba b) x k = true) ∧ (y = k ∨ adj (bd b) y k = true) then
              let e := bm b * val x y k + bu b 0 x + bu b 1 y + bu b 2 k
              decide (0 ≤ e ∧ (e = 0 → (i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧
                (i = j → x ≠ y)))
            else true
        else true
  let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
  let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
  let U := 2^32768-1
  let X (b : ℕ) := (U / (2^(2^b*2)-1)) * ((2^(2^b)-1) * 2^(2^b))
  let B (x y : C) := X (bitIndex (min x y) (max x y))
  let ban (v w : C) := ex fun x => ex fun y =>
    if x < y && A x y then ex fun r => ex fun s =>
      if r < s && x != r && x != s && y != r && y != s &&
          x != v && x != w && y != v && y != w &&
          r != v && r != w && s != v && s != w then B r s
      else 0
    else 0

  let one (x y k : C) := (if x = k then U else B x k) &&&
    (if y = k then U else U ^^^ ban y k)
  let ok := al fun x => al fun y =>
    if x < y && A x y then ex (one x y) ||| ex (one y x) else U
  let covers (q : C → C) (v d : ℕ) :=
    L2a_aux18 v U (fun x y => U ^^^ B (q x) (q y)) &&&
    L2a_aux18 d U (fun x y => ban (q x) (q y))
  let matchPair (n b : ℕ) :=
    covers (perm n) (ba b) (bd b) ||| covers (perm n) (bd b) (ba b)
  let hit := blocks.foldr (fun b r => group.foldr (fun n s => matchPair n b ||| s) 0 ||| r) 0
  ((∀ x y, val x y 0 + val x y 1 + val x y 2 + val x y 3 + val x y 4 + val x y 5 = 0) ∧
    group.all valid = true ∧
    blocks.all accepted = true ∧ (U ^^^ ok ||| hit) = U) →
    ∀ {P : PairTable} {m : Mix}, Doubly P → Fits {Q | Doubly Q} P m →
      ∀ p : Perm, (∀ x y, A x y = true → Edge P (p x) (p y)) →
        (∀ x y, Edge P (p x) (p y) → F x y = true) →
        (t ≠ 0 → ∃ x, 0 < P x x) → False := by
  intro adj A F coord perm get W val ba bd bi bj bm raw bu all valid accepted
    ex al U X B ban one ok covers matchPair hit htest P m hp h p low upp loop
  obtain ⟨hz,hg,ha,hc⟩ := htest
  have zero (x y : C) : ∑ z, val x y z = 0 := by rw [Fin.sum_univ_six]; exact hz x y
  have sym (x y z : C) : val y x z = val x y z := by
    unfold val; rw [min_comm y x,max_comm y x]
  apply L2a_aux50 hp h p val zero
  intro Q R comp fits
  obtain ⟨z,hu,hz',both,right⟩ := L2a_aux49 p A low comp fits
  change U.testBit z = true at hu
  change ok.testBit z = true at hz'
  change ∀ x y, Edge Q (p x) (p y) → (B x y).testBit z = true at both
  change ∀ x y, Edge R (p x) (p y) → (ban x y).testBit z = true → False at right
  have hi := hu
  rw [← hc,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_xor,hu,hz'] at hi
  have hi' : hit.testBit z = true := hi.resolve_left (by decide)
  obtain ⟨b,hb,hitb⟩ := L2a_aux12 blocks
    (fun b => group.foldr (fun n s => matchPair n b ||| s) 0) hi'
  obtain ⟨l,hl,hitl⟩ := L2a_aux12 group (fun n => matchPair n b) hitb
  have every (f : C → Bool) (e : all f = true) (x : C) : f x = true := by
    simp only [all,Bool.and_eq_true] at e
    obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := e
    fin_cases x <;> assumption
  have hg' := List.all_eq_true.mp hg l hl
  have ha' := List.all_eq_true.mp ha b hb
  let f (x y : C) :=
    decide (perm l x = perm l y → x = y) &&
      decide (A (perm l x) (perm l y) = A x y ∧ F (perm l x) (perm l y) = F x y) &&
      (if x ≤ y then all fun z => decide (val (perm l x) (perm l y) (perm l z) = val x y z) else true)
  have ff (x y : C) : f x y = true :=
    every (f x) (every (fun x => all (f x)) hg' x) y
  simp only [f,Bool.and_eq_true,decide_eq_true_eq] at ff
  have inj (x y : C) := (ff x y).1.1
  have aut (x y : C) := (ff x y).1.2
  have ordered (x y z : C) (he : x ≤ y) : val (perm l x) (perm l y) (perm l z) = val x y z := by
    have hh := (ff x y).2
    rw [if_pos he] at hh
    exact of_decide_eq_true (every (fun z => decide (val (perm l x) (perm l y) (perm l z) = val x y z)) hh z)
  have pres (x y z : C) : val (perm l x) (perm l y) (perm l z) = val x y z := by
    rcases le_total x y with le|le
    · exact ordered x y z le
    rw [sym (perm l y) (perm l x),sym y x]
    exact ordered y x z le
  unfold accepted at ha'
  rw [Bool.and_eq_true,decide_eq_true_eq] at ha'
  obtain ⟨key,full⟩ := ha'
  let cell (x y k : C) :=
    if (x = k ∨ adj (ba b) x k = true) ∧ (y = k ∨ adj (bd b) y k = true) then
      let i := bi b
      let j := bj b
      let e := bm b * val x y k + bu b 0 x + bu b 1 y + bu b 2 k
      decide (0 ≤ e ∧ (e = 0 → (i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧
        (i = j → x ≠ y)))
    else true
  let row (x y : C) := if x = y ∨ F x y = true then all (cell x y) else true
  have bounds (x y : C) (e : x = y ∨ F x y = true) (k : C)
      (e1 : x = k ∨ adj (ba b) x k = true) (e2 : y = k ∨ adj (bd b) y k = true) :
      let i := bi b
      let j := bj b
      let v := bm b * val x y k + bu b 0 x + bu b 1 y + bu b 2 k
      0 ≤ v ∧ (v = 0 → (i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧
        (i = j → x ≠ y)) := by
    have hxy := every (row x) (every (fun x => all (row x)) full x) y
    unfold row at hxy
    rw [if_pos e] at hxy
    have ht := every (cell x y) hxy k
    unfold cell at ht
    rw [if_pos (And.intro e1 e2)] at ht
    exact of_decide_eq_true ht
  let q : Perm := Equiv.ofBijective (perm l) (Finite.injective_iff_bijective.mp inj)
  let r := q.trans p
  let i := bi b
  let j := bj b
  let n := bm b
  let u := bu b 0
  let v := bu b 1
  let w := bu b 2
  have sn (s : ℕ) : ∑ x, bu b s x = 0 := by
    rw [Fin.sum_univ_six]
    change raw b s 0 + raw b s 1 + raw b s 2 + raw b s 3 + raw b s 4 +
      -(raw b s 0 + raw b s 1 + raw b s 2 + raw b s 3 + raw b s 4) = 0
    exact add_neg_cancel _
  have hn : 0 < n := by unfold n bm; exact Int.ofNat_lt.mpr (Nat.zero_lt_succ _)
  have edge {x y : C} (e : x = y ∨ Edge P (r x) (r y)) : x = y ∨ F x y = true := by
    refine e.imp_right fun h' => ?_
    rw [← (aut x y).2]
    exact upp _ _ h'
  have choose : ∃ i' j', (0 < P (r i') (r j') ∨ 0 < P (r j') (r i')) ∧
      ∀ x y, ((i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧ (i = j → x ≠ y)) →
        ¬ (x = i' ∧ y = j' ∨ x = j' ∧ y = i') := by
    rcases key with e|⟨he,ht⟩
    · have live := low (q i) (q j) (by exact (aut i j).1.trans e)
      have ne : i ≠ j := fun eq => live.1 (congrArg (fun x => p (q x)) eq)
      exact ⟨i,j,L2a_aux4 live,fun _ _ h' => h'.1 ne⟩
    obtain ⟨d,hd⟩ := loop ht
    obtain ⟨k,rfl⟩ := r.surjective d
    refine ⟨k,k,Or.inl hd,?_⟩
    intro x y hy hh
    apply hy.2 he
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  obtain ⟨i',j',live,avoid⟩ := choose
  have sup (a d : ℕ) (cover : (covers (perm l) a d).testBit z = true) :
      (∀ x k, (x = k ∨ Edge Q (r x) (r k)) → x = k ∨ adj a x k = true) ∧
      (∀ y k, (y = k ∨ Edge R (r y) (r k)) → y = k ∨ adj d y k = true) := by
    have hold (x y : C) (hxy : x < y) :
        (Edge Q (p (q x)) (p (q y)) → adj a x y = true) ∧
        (Edge R (p (q x)) (p (q y)) → adj d x y = true) := by
      have hy : (L2a_aux18 a U (fun i j => U ^^^ B (q i) (q j)) &&&
        L2a_aux18 d U (fun i j => ban (q i) (q j))).testBit z = true := cover
      rw [Nat.testBit_and, Bool.and_eq_true] at hy
      have hA := L2a_aux19 _ _ _ _ hy.1 x y hxy
      have hD := L2a_aux19 _ _ _ _ hy.2 x y hxy
      change (if adj a x y then U else U ^^^ B (q x) (q y)).testBit z = true at hA
      change (if adj d x y then U else ban (q x) (q y)).testBit z = true at hD
      constructor
      · intro he
        by_contra hn
        rw [if_neg hn,Nat.testBit_xor,hu,both _ _ he] at hA
        contradiction
      intro he
      by_contra hn
      rw [if_neg hn] at hD
      exact right _ _ he hD
    have sym (b : ℕ) (x y : C) : adj b x y = adj b y x := by
      unfold adj; rw [min_comm x y,max_comm x y]; simp only [ne_comm]
    constructor
    · intro x k hh
      rcases hh with e|e
      · exact Or.inl e
      right
      rcases lt_or_gt_of_ne (show x ≠ k from fun eq => e.1 (congrArg r eq)) with h|h
      · exact (hold _ _ h).1 e
      rw [sym]; exact (hold _ _ h).1 (L2a_aux3 e)
    intro y k hh
    rcases hh with e|e
    · exact Or.inl e
    right
    rcases lt_or_gt_of_ne (show y ≠ k from fun eq => e.1 (congrArg r eq)) with h|h
    · exact (hold _ _ h).2 e
    rw [sym]; exact (hold _ _ h).2 (L2a_aux3 e)
  refine ⟨q,pres,?_⟩
  unfold matchPair at hitl
  rw [Nat.testBit_or,Bool.or_eq_true] at hitl
  rcases hitl with cov|cov
  · refine ⟨n,u,v,w,i',j',hn,sn 0,sn 1,sn 2,live,?_⟩
    intro x y k e1 e2 e3
    obtain ⟨eQ,eR⟩ := sup _ _ cov
    obtain ⟨nn,eq⟩ := bounds x y (edge e1) k (eQ x k e2) (eR y k e3)
    exact ⟨nn,fun h0 => avoid x y (eq h0)⟩
  refine ⟨n,v,u,w,i',j',hn,sn 1,sn 0,sn 2,live,?_⟩
  intro x y k e1 e2 e3
  obtain ⟨eQ,eR⟩ := sup _ _ cov
  have e : y = x ∨ Edge P (r y) (r x) := e1.imp Eq.symm L2a_aux3
  have hh := bounds y x (edge e) k (eR y k e3) (eQ x k e2)
  dsimp only at hh ⊢
  rw [sym x y,add_right_comm (bm b * val x y k)] at hh
  refine ⟨hh.1,?_⟩
  intro he hh'
  apply avoid y x (hh.2 he)
  exact hh'.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm)

theorem L2a_aux52 (b : ℕ) :
    let adj (b : ℕ) (x y : C) := decide (x ≠ y) && b.testBit (bitIndex (min x y) (max x y))
    ∀ P : PairTable, Shape P b → ∃ p : Perm, ∀ x y, Edge P (p x) (p y) ↔ adj b x y = true := by
  intro adj P hs
  obtain ⟨p,hs⟩ := hs
  refine ⟨p,?_⟩
  intro x y
  by_cases h : x = y
  · simp [h,Edge,adj]
  unfold adj
  rw [decide_eq_true h, Bool.true_and]
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [min_eq_left hl.le,max_eq_right hl.le]; exact hs x y hl
  rw [min_eq_right hl.le,max_eq_left hl.le,← hs y x hl]
  exact ⟨L2a_aux3,L2a_aux3⟩

theorem L2a_aux53 {P : PairTable} {m : Mix} (hp : Doubly P) (h : Fits {Q | Doubly Q} P m)
    (a c t : ℕ) (cases : List ℕ) :
    let adj (b : ℕ) (x y : C) := decide (x ≠ y) && b.testBit (bitIndex (min x y) (max x y))
    let perm (n : ℕ) (i : C) := (⟨((n >>> (3*i.val)) % 8) % 6, Nat.mod_lt _ (by decide)⟩ : C)
    (∀ {V : PairTable} {r : Mix}, Doubly V → Fits {Q | Doubly Q} V r →
      ∀ p : Perm, (∀ x y, adj a x y = true → Edge V (p x) (p y)) →
        (∀ x y, Edge V (p x) (p y) → adj c x y = true) →
        (t ≠ 0 → ∃ x, 0 < V x x) → False) →
    (∀ v ∈ cases,
      let q := perm (v >>> 15)
      let b := v % 32768
      (∀ x y, q x = q y → x = y) ∧
      ∀ x y, (adj a x y = true → adj b (q x) (q y) = true) ∧
        (adj b (q x) (q y) = true → adj c x y = true)) →
    ∀ b ∈ cases.map (fun v => v % 32768), Shape P b → (t ≠ 0 ∧ NoLoops P) := by
  intro adj perm rule good b hb hs
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  obtain ⟨inj,bds⟩ := good v hv
  let q : Perm := Equiv.ofBijective (perm (v >>> 15)) (Finite.injective_iff_bijective.mp inj)
  obtain ⟨p,hm⟩ := L2a_aux52 _ P hs
  have contra := rule hp h (q.trans p)
    (fun x y h' => (hm _ _).mpr ((bds x y).1 h'))
    (fun x y h' => (bds x y).2 ((hm (q x) (q y)).mp h'))
  refine ⟨fun ht => contra fun hne => (hne ht).elim,?_⟩
  intro i
  exact le_antisymm (not_lt.mp fun h' => contra fun _ => ⟨i,h'⟩) (hp.1 i i)

theorem L2a_aux54 {P : PairTable} (hp : Doubly P) :
  let allowed := [0,1,3,36,7,35,37,44,60,120,616,632,5905,656,920,760,662,692,657,684]
  ∀ b ∈ (allowed : List ℕ), Shape P b → Candidate 0 P ∨ Shape P 684 := by
  intro allowed b hb hs
  have h : ∀ b ∈ allowed, b ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905] : List ℕ) ∨
      b = 656 ∨ b = 920 ∨ b = 760 ∨ b = 662 ∨ b = 692 ∨ b = 657 ∨ b = 684 := by decide +kernel
  rcases h b hb with e|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨hp,Or.inl ⟨b,e,hs⟩⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inl ⟨hs,by intro g; omega⟩)⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inr (Or.inl ⟨hs,by intro g; omega⟩))⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide,hs⟩))))⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide,hs⟩)))))⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide,hs⟩))))))⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide,hs⟩))))))⟩
  exact Or.inr hs

theorem L2a_aux55 {P : PairTable} (hp : Doubly P) {b : ℕ} (hs : Shape P b)
    (e : b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) : Candidate 0 P ∨ Shape P 684 :=
  Or.inl ⟨hp,Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨b,e.1,hs⟩,e.2⟩)))⟩

theorem L2a_aux56 {P : PairTable} {m : Mix}
    (hp : Doubly P) (h : Fits {Q | Doubly Q} P m)
    (p : Perm) (len : ℕ) (score : ℕ → C → C → C → ℤ)
    (zero : ∀ t, t < len → ∀ x y, ∑ z, score t x y z = 0)
    (rule : ∀ Q R : PairTable, Compatible P Q R →
      (∀ x y, 0 < P (p x) (p y) → ∃ z,
        (x = z ∨ Edge Q (p x) (p z)) ∧ (y = z ∨ Edge R (p y) (p z))) →
      ∃ endAt : ℕ, endAt < len ∧ ∀ t, t ≤ endAt →
      let W := score t
      ∃ q : Perm, (∀ x y z, W (q x) (q y) (q z) = W x y z) ∧
        ∃ (n : ℤ) (u v w : C → ℤ) (i j : C),
          0 < n ∧ (∑ x, u x) = 0 ∧ (∑ x, v x) = 0 ∧ (∑ x, w x) = 0 ∧
          (0 < P (p (q i)) (p (q j)) ∨ 0 < P (p (q j)) (p (q i))) ∧
          ∀ x y z, (x = y ∨ Edge P (p (q x)) (p (q y))) →
            (x = z ∨ Edge Q (p (q x)) (p (q z))) →
            (y = z ∨ Edge R (p (q y)) (p (q z))) →
            let e := n * W x y z + u x + v y + w z
            0 ≤ e ∧ (t = endAt → e = 0 → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i))) :
    False := by
  let F (t : ℕ) (l : Slot) := ∑ x, ∑ y, ∑ z, (score t x y z : ℝ) * m.t l (p x) (p y) (p z)
  let prop (s : ℕ) (l : Slot) :=
    ∃ r, r < len ∧ s ≤ r ∧ ∀ t, t ≤ r → 0 ≤ F t l ∧ (t = r → 0 < F t l)
  have start (l : Slot) (hl : 0 < m.w l) : prop 0 l := by
    obtain ⟨⟨hn,-,hb,hd,hc⟩,eq⟩ := h.2.2.1 l hl
    let T := m.t l
    rw [eq] at hc
    change Doubly (xz T) at hb
    change Doubly (yz T) at hd
    have possible (x y : C) (hxy : 0 < P (p x) (p y)) :
        ∃ z, (x = z ∨ Edge (xz T) (p x) (p z)) ∧ (y = z ∨ Edge (yz T) (p y) (p z)) := by
      rw [← eq] at hxy
      obtain ⟨t,-,ht⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun t _ => hn (p x) (p y) t)).mp hxy
      obtain ⟨z,rfl⟩ := p.surjective t
      have b : 0 < xz T (p x) (p z) := ht.trans_le (L2a_aux1 _ (fun y => hn (p x) y (p z)) (p y))
      have c : 0 < yz T (p y) (p z) := ht.trans_le (L2a_aux1 _ (fun x => hn x (p y) (p z)) (p x))
      refine ⟨z,?_,?_⟩
      · by_cases e : x = z
        · exact Or.inl e
        exact Or.inr ⟨p.injective.ne e,add_pos_of_pos_of_nonneg b (hb.1 _ _)⟩
      by_cases e : y = z
      · exact Or.inl e
      exact Or.inr ⟨p.injective.ne e,add_pos_of_pos_of_nonneg c (hd.1 _ _)⟩
    obtain ⟨endAt,hend,steps⟩ := rule _ _ hc possible
    refine ⟨endAt,hend,Nat.zero_le _,?_⟩
    intro t ht
    let W := score t
    obtain ⟨q,pres,n,u,v,w,i,j,hn',hu,hv,hw,live,hbnd⟩ := steps t ht
    let r := q.trans p
    let D (x y k : C) := T (r x) (r y) (r k)
    have xyD (x y : C) : ∑ k, D x y k = P (r x) (r y) := by
      rw [← eq]; exact r.sum_comp (T (r x) (r y))
    have tx (x : C) : ∑ y, ∑ k, D x y k = 1 := by
      simp_rw [xyD]; exact (r.sum_comp (P (r x))).trans (hp.2.1 _)
    have ty (y : C) : ∑ x, ∑ k, D x y k = 1 := by
      simp_rw [xyD]
      exact (r.sum_comp (fun t => P t (r y))).trans (hp.2.2 _)
    have tz (k : C) : ∑ x, ∑ y, D x y k = 1 := by
      have dd (x : C) : ∑ y, D x y k = xz T (r x) (r k) := r.sum_comp (fun t => T (r x) t (r k))
      simp_rw [dd]
      exact (r.sum_comp (fun t => xz T t (r k))).trans (hb.2.2 _)
    have bounds (x y z : C) (h : 0 < D x y z) :
        (x = y ∨ Edge P (r x) (r y)) ∧ (x = z ∨ Edge (xz T) (r x) (r z)) ∧
        (y = z ∨ Edge (yz T) (r y) (r z)) := by
      have a : 0 < P (r x) (r y) := by
        rw [← eq]; exact h.trans_le (L2a_aux1 _ (hn (r x) (r y)) (r z))
      have b : 0 < xz T (r x) (r z) := h.trans_le (L2a_aux1 _ (fun y => hn (r x) y (r z)) (r y))
      have c : 0 < yz T (r y) (r z) := h.trans_le (L2a_aux1 _ (fun x => hn x (r y) (r z)) (r x))
      refine ⟨?_,?_,?_⟩
      · by_cases e : x = y
        · exact Or.inl e
        exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg a (hp.1 _ _)⟩
      · by_cases e : x = z
        · exact Or.inl e
        exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg b (hb.1 _ _)⟩
      by_cases e : y = z
      · exact Or.inl e
      exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg c (hd.1 _ _)⟩
    have non (x y z : C) (h : 0 < D x y z) : 0 ≤ n * W x y z + u x + v y + w z := by
      obtain ⟨a,b,c⟩ := bounds x y z h
      exact (hbnd x y z a b c).1
    have eqs : (∑ x, ∑ y, ∑ z, (W x y z : ℝ) * D x y z) = F t l := by
      let A (x y z : C) := (W x y z : ℝ) * T (p x) (p y) (p z)
      have e1 (x y : C) : ∑ z, (W x y z : ℝ) * D x y z = ∑ z, A (q x) (q y) z := by
        rw [← Equiv.sum_comp q (A (q x) (q y))]
        apply Finset.sum_congr rfl
        intro z _
        unfold A
        rw [show W (q x) (q y) (q z) = W x y z from pres x y z]
        rfl
      have e2 (x : C) : (∑ y, ∑ z, A (q x) (q y) z) = ∑ y, ∑ z, A (q x) y z :=
        Equiv.sum_comp q (fun y => ∑ z, A (q x) y z)
      simp_rw [e1,e2]
      exact Equiv.sum_comp q (fun x => ∑ y, ∑ z, A x y z)
    have dh := L2a_aux14 D (fun x y z => hn _ _ _) tx ty tz W n u v w hu hv hw non
    dsimp only at dh
    rw [eqs] at dh
    refine ⟨(mul_nonneg_iff_of_pos_left (Int.cast_pos.mpr hn' : (0 : ℝ) < n)).mp dh.1,?_⟩
    intro heq
    apply (mul_pos_iff_of_pos_left (Int.cast_pos.mpr hn' : (0 : ℝ) < n)).mp
    refine lt_of_le_of_ne dh.1 ?_
    intro hh
    have get (x y : C) (hxy : 0 < P (r x) (r y)) :
        ¬ (x = i ∧ y = j ∨ x = j ∧ y = i) := by
      rw [← xyD] at hxy
      obtain ⟨z,-,pos⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun z _ => show 0 ≤ D x y z from hn _ _ _)).mp hxy
      obtain ⟨a,b,c⟩ := bounds _ _ _ pos
      exact (hbnd x y z a b c).2 heq (dh.2 hh.symm x y z pos)
    rcases live with e|e
    · exact get i j e (Or.inl ⟨rfl,rfl⟩)
    exact get j i e (Or.inr ⟨rfl,rfl⟩)
  have advance (s : ℕ) (hs : s ≤ len) : ∀ l, 0 < m.w l → prop s l := by
    induction s with
    | zero => exact start
    | succ s ih =>
      have prev := ih (by omega)
      have nn (l : Slot) (hl : 0 < m.w l) : 0 ≤ F s l := by
        obtain ⟨k,_,hks,hh⟩ := prev l hl
        exact (hh s hks).1
      have ev := L2a_aux15 h p (score s) (zero s (by omega)) nn
      intro l hl
      obtain ⟨k,hk,hks,hh⟩ := prev l hl
      have ne : s ≠ k := fun he => ((hh s hks).2 he).ne' (ev l hl)
      exact ⟨k,hk,by omega,hh⟩
  have pos : 0 < ∑ l, m.w l := by rw [h.2.1]; norm_num
  obtain ⟨l,-,hl⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => h.1 i)).mp pos
  obtain ⟨k,hk,hh,_⟩ := advance len le_rfl l hl
  omega

set_option maxHeartbeats 250000 in
theorem L2a_aux57 (a c t len gw g mw pw : ℕ) (group blocks : List ℕ) :
  let adj (b : ℕ) (x y : C) :=
    decide (x ≠ y) && b.testBit (bitIndex (min x y) (max x y))
  let A := adj a
  let F := adj c
  let coord (n : ℕ) (i : ℕ) := (⟨((n >>> i) % 8) % 6,Nat.mod_lt _ (by decide)⟩ : C)
  let perm (n : ℕ) (i : C) := coord n (3*i.val)
  let get (n s i : ℕ) : ℤ := (((n >>> i) % (2^s) : ℕ) : ℤ) - ↑(2^(s-1) : ℕ)
  let price (d : ℕ) (x y z : C) := get g gw (gw * (126*d + 6*(x.val + y.val*(y.val+1)/2) + z.val))
  let score (d : ℕ) (x y z : C) := price d (min x y) (max x y) z
  let ba (b : ℕ) := b % 32768
  let bd (b : ℕ) := (b >>> 15) % 32768
  let bi (b : ℕ) := coord b 30
  let bj (b : ℕ) := coord b 33
  let last (b : ℕ) := (b >>> 36) % 4
  let base (d : ℕ) := 38 + (mw + 15*pw)*d
  let mult (d b : ℕ) := ((((b >>> base d) % (2^mw)) + 1 : ℕ) : ℤ)
  let num (d b r s : ℕ) := get b pw (base d+mw+pw*(r*5+s))
  let potential (d b r : ℕ) (i : C) :=
    let raw := num d
    if i = 5 then
      -(raw b r 0 + raw b r 1 + raw b r 2 + raw b r 3 + raw b r 4) else raw b r i.val
  let all (f : C → Bool) := f 0 && f 1 && f 2 && f 3 && f 4 && f 5
  let valid (n d : ℕ) :=
    let val := score d
    let q := perm n
    all fun x => all fun y =>
      decide (q x = q y → x = y) &&
      decide (A (q x) (q y) = A x y ∧ F (q x) (q y) = F x y) &&
      (if x ≤ y then all fun z => decide (val (q x) (q y) (q z) = val x y z) else true)
  let accepted (b d : ℕ) :=
    let val := score d
    let bm := mult d
    let bu := potential d
    let i := bi b
    let j := bj b
    decide (A i j = true ∨ (i = j ∧ t ≠ 0)) &&
      all fun x => all fun y =>
        if x = y ∨ F x y = true then
          all fun k =>
            if (x = k ∨ adj (ba b) x k = true) ∧ (y = k ∨ adj (bd b) y k = true) then
              let e := bm b * val x y k + bu b 0 x + bu b 1 y + bu b 2 k
              decide (0 ≤ e ∧ (d = last b → e = 0 → (i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧
                (i = j → x ≠ y)))
            else true
        else true
  let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
  let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
  let U := 2^32768-1
  let X (b : ℕ) := (U / (2^(2^b*2)-1)) * ((2^(2^b)-1) * 2^(2^b))
  let B (x y : C) := X (bitIndex (min x y) (max x y))
  let ban (v w : C) := ex fun x => ex fun y =>
    if x < y && A x y then ex fun r => ex fun s =>
      if r < s && x != r && x != s && y != r && y != s &&
          x != v && x != w && y != v && y != w &&
          r != v && r != w && s != v && s != w then B r s
      else 0
    else 0

  let one (x y k : C) := (if x = k then U else B x k) &&&
    (if y = k then U else U ^^^ ban y k)
  let ok := al fun x => al fun y =>
    if x < y && A x y then ex (one x y) ||| ex (one y x) else U
  let covers (q : C → C) (v d : ℕ) :=
    L2a_aux18 v U (fun x y => U ^^^ B (q x) (q y)) &&&
    L2a_aux18 d U (fun x y => ban (q x) (q y))
  let matchPair (n b : ℕ) :=
    covers (perm n) (ba b) (bd b) ||| covers (perm n) (bd b) (ba b)
  let hit := blocks.foldr (fun b r => group.foldr (fun n s => matchPair n b ||| s) 0 ||| r) 0
  ((List.range len).all (fun d => let val := score d
     decide (∀ x y, val x y 0 + val x y 1 + val x y 2 + val x y 3 + val x y 4 + val x y 5 = 0)) = true ∧
    group.all (fun n => (List.range len).all (valid n)) = true ∧
    blocks.all (fun b => decide (last b < len) && (List.range (last b + 1)).all (accepted b)) = true ∧ (U ^^^ ok ||| hit) = U) →
    ∀ {P : PairTable} {m : Mix}, Doubly P → Fits {Q | Doubly Q} P m →
      ∀ p : Perm, (∀ x y, A x y = true → Edge P (p x) (p y)) →
        (∀ x y, Edge P (p x) (p y) → F x y = true) →
        (t ≠ 0 → ∃ x, 0 < P x x) → False := by
  intro adj A F coord perm get price score ba bd bi bj last base mult num potential all valid accepted
    ex al U X B ban one ok covers matchPair hit htest P m hp h p low upp loop
  obtain ⟨hz,hg,ha,hc⟩ := htest
  have zero (d : ℕ) (hd : d < len) (x y : C) : ∑ z, score d x y z = 0 := by
    rw [Fin.sum_univ_six]
    have hh := List.all_eq_true.mp hz d (List.mem_range.mpr hd)
    exact of_decide_eq_true hh x y
  apply L2a_aux56 hp h p len score zero
  intro Q R comp fits
  obtain ⟨z,hu,hz',both,right⟩ := L2a_aux49 p A low comp fits
  change U.testBit z = true at hu
  change ok.testBit z = true at hz'
  change ∀ x y, Edge Q (p x) (p y) → (B x y).testBit z = true at both
  change ∀ x y, Edge R (p x) (p y) → (ban x y).testBit z = true → False at right
  have hi := hu
  rw [← hc,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_xor,hu,hz'] at hi
  have hi' : hit.testBit z = true := hi.resolve_left (by decide)
  obtain ⟨b,hb,hitb⟩ := L2a_aux12 blocks
    (fun b => group.foldr (fun n s => matchPair n b ||| s) 0) hi'
  obtain ⟨l,hl,hitl⟩ := L2a_aux12 group (fun n => matchPair n b) hitb
  have every (f : C → Bool) (e : all f = true) (x : C) : f x = true := by
    simp only [all,Bool.and_eq_true] at e
    obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := e
    fin_cases x <;> assumption
  have chk := List.all_eq_true.mp ha b hb
  rw [Bool.and_eq_true,decide_eq_true_eq] at chk
  refine ⟨last b,chk.1,?_⟩
  intro d hd val
  let bm := mult d
  let raw := num d
  let bu := potential d
  have sym (x y z : C) : val y x z = val x y z := by
    unfold val score; rw [min_comm y x,max_comm y x]
  have hg' := List.all_eq_true.mp (List.all_eq_true.mp hg l hl) d
    (List.mem_range.mpr (show d < len by omega))
  have ha' := List.all_eq_true.mp chk.2 d (List.mem_range.mpr (show d < last b + 1 by omega))
  let f (x y : C) :=
    decide (perm l x = perm l y → x = y) &&
      decide (A (perm l x) (perm l y) = A x y ∧ F (perm l x) (perm l y) = F x y) &&
      (if x ≤ y then all fun z => decide (val (perm l x) (perm l y) (perm l z) = val x y z) else true)
  have ff (x y : C) : f x y = true :=
    every (f x) (every (fun x => all (f x)) hg' x) y
  simp only [f,Bool.and_eq_true,decide_eq_true_eq] at ff
  have inj (x y : C) := (ff x y).1.1
  have aut (x y : C) := (ff x y).1.2
  have ordered (x y z : C) (he : x ≤ y) : val (perm l x) (perm l y) (perm l z) = val x y z := by
    have hh := (ff x y).2
    rw [if_pos he] at hh
    exact of_decide_eq_true (every (fun z => decide (val (perm l x) (perm l y) (perm l z) = val x y z)) hh z)
  have pres (x y z : C) : val (perm l x) (perm l y) (perm l z) = val x y z := by
    rcases le_total x y with le|le
    · exact ordered x y z le
    rw [sym (perm l y) (perm l x),sym y x]
    exact ordered y x z le
  unfold accepted at ha'
  rw [Bool.and_eq_true,decide_eq_true_eq] at ha'
  obtain ⟨key,full⟩ := ha'
  let cell (x y k : C) :=
    if (x = k ∨ adj (ba b) x k = true) ∧ (y = k ∨ adj (bd b) y k = true) then
      let i := bi b
      let j := bj b
      let e := bm b * val x y k + bu b 0 x + bu b 1 y + bu b 2 k
      decide (0 ≤ e ∧ (d = last b → e = 0 → (i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧
        (i = j → x ≠ y)))
    else true
  let row (x y : C) := if x = y ∨ F x y = true then all (cell x y) else true
  have bounds (x y : C) (e : x = y ∨ F x y = true) (k : C)
      (e1 : x = k ∨ adj (ba b) x k = true) (e2 : y = k ∨ adj (bd b) y k = true) :
      let i := bi b
      let j := bj b
      let v := bm b * val x y k + bu b 0 x + bu b 1 y + bu b 2 k
      0 ≤ v ∧ (d = last b → v = 0 → (i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧
        (i = j → x ≠ y)) := by
    have hxy := every (row x) (every (fun x => all (row x)) full x) y
    unfold row at hxy
    rw [if_pos e] at hxy
    have ht := every (cell x y) hxy k
    unfold cell at ht
    rw [if_pos (And.intro e1 e2)] at ht
    exact of_decide_eq_true ht
  let q : Perm := Equiv.ofBijective (perm l) (Finite.injective_iff_bijective.mp inj)
  let r := q.trans p
  let i := bi b
  let j := bj b
  let n := bm b
  let u := bu b 0
  let v := bu b 1
  let w := bu b 2
  have sn (s : ℕ) : ∑ x, bu b s x = 0 := by
    rw [Fin.sum_univ_six]
    change raw b s 0 + raw b s 1 + raw b s 2 + raw b s 3 + raw b s 4 +
      -(raw b s 0 + raw b s 1 + raw b s 2 + raw b s 3 + raw b s 4) = 0
    exact add_neg_cancel _
  have hn : 0 < n := by unfold n bm mult; exact Int.ofNat_lt.mpr (Nat.zero_lt_succ _)
  have edge {x y : C} (e : x = y ∨ Edge P (r x) (r y)) : x = y ∨ F x y = true := by
    refine e.imp_right fun h' => ?_
    rw [← (aut x y).2]
    exact upp _ _ h'
  have choose : ∃ i' j', (0 < P (r i') (r j') ∨ 0 < P (r j') (r i')) ∧
      ∀ x y, ((i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧ (i = j → x ≠ y)) →
        ¬ (x = i' ∧ y = j' ∨ x = j' ∧ y = i') := by
    rcases key with e|⟨he,ht⟩
    · have live := low (q i) (q j) (by exact (aut i j).1.trans e)
      have ne : i ≠ j := fun eq => live.1 (congrArg (fun x => p (q x)) eq)
      exact ⟨i,j,L2a_aux4 live,fun _ _ h' => h'.1 ne⟩
    obtain ⟨d,hd⟩ := loop ht
    obtain ⟨k,rfl⟩ := r.surjective d
    refine ⟨k,k,Or.inl hd,?_⟩
    intro x y hy hh
    apply hy.2 he
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  obtain ⟨i',j',live,avoid⟩ := choose
  have sup (a d : ℕ) (cover : (covers (perm l) a d).testBit z = true) :
      (∀ x k, (x = k ∨ Edge Q (r x) (r k)) → x = k ∨ adj a x k = true) ∧
      (∀ y k, (y = k ∨ Edge R (r y) (r k)) → y = k ∨ adj d y k = true) := by
    have hold (x y : C) (hxy : x < y) :
        (Edge Q (p (q x)) (p (q y)) → adj a x y = true) ∧
        (Edge R (p (q x)) (p (q y)) → adj d x y = true) := by
      have hy : (L2a_aux18 a U (fun i j => U ^^^ B (q i) (q j)) &&&
        L2a_aux18 d U (fun i j => ban (q i) (q j))).testBit z = true := cover
      rw [Nat.testBit_and, Bool.and_eq_true] at hy
      have hA := L2a_aux19 _ _ _ _ hy.1 x y hxy
      have hD := L2a_aux19 _ _ _ _ hy.2 x y hxy
      change (if adj a x y then U else U ^^^ B (q x) (q y)).testBit z = true at hA
      change (if adj d x y then U else ban (q x) (q y)).testBit z = true at hD
      constructor
      · intro he
        by_contra hn
        rw [if_neg hn,Nat.testBit_xor,hu,both _ _ he] at hA
        contradiction
      intro he
      by_contra hn
      rw [if_neg hn] at hD
      exact right _ _ he hD
    have sym (b : ℕ) (x y : C) : adj b x y = adj b y x := by
      unfold adj; rw [min_comm x y,max_comm x y]; simp only [ne_comm]
    constructor
    · intro x k hh
      rcases hh with e|e
      · exact Or.inl e
      right
      rcases lt_or_gt_of_ne (show x ≠ k from fun eq => e.1 (congrArg r eq)) with h|h
      · exact (hold _ _ h).1 e
      rw [sym]; exact (hold _ _ h).1 (L2a_aux3 e)
    intro y k hh
    rcases hh with e|e
    · exact Or.inl e
    right
    rcases lt_or_gt_of_ne (show y ≠ k from fun eq => e.1 (congrArg r eq)) with h|h
    · exact (hold _ _ h).2 e
    rw [sym]; exact (hold _ _ h).2 (L2a_aux3 e)
  refine ⟨q,pres,?_⟩
  unfold matchPair at hitl
  rw [Nat.testBit_or,Bool.or_eq_true] at hitl
  rcases hitl with cov|cov
  · refine ⟨n,u,v,w,i',j',hn,sn 0,sn 1,sn 2,live,?_⟩
    intro x y k e1 e2 e3
    obtain ⟨eQ,eR⟩ := sup _ _ cov
    obtain ⟨nn,eq⟩ := bounds x y (edge e1) k (eQ x k e2) (eR y k e3)
    exact ⟨nn,fun hd h0 => avoid x y (eq hd h0)⟩
  refine ⟨n,v,u,w,i',j',hn,sn 1,sn 0,sn 2,live,?_⟩
  intro x y k e1 e2 e3
  obtain ⟨eQ,eR⟩ := sup _ _ cov
  have e : y = x ∨ Edge P (r y) (r x) := e1.imp Eq.symm L2a_aux3
  have hh := bounds y x (edge e) k (eR y k e3) (eQ x k e2)
  dsimp only at hh ⊢
  rw [sym x y,add_right_comm (bm b * val x y k)] at hh
  refine ⟨hh.1,?_⟩
  intro heq he hh'
  apply avoid y x (hh.2 heq he)
  exact hh'.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm)

theorem L2a_aux58 {P : PairTable} {m : Mix}
    (hp : Doubly P) (h : Fits {Q | Doubly Q} P m)
    (p : Perm) (W : C → C → C → ℤ) (zero : ∀ x y, ∑ z, W x y z = 0)
    (bridge : Edge P (p 0) (p 2))
    (rule : ∀ Q R : PairTable, Compatible P Q R →
      (∀ x y, 0 < P (p x) (p y) → ∃ z,
        (x = z ∨ Edge Q (p x) (p z)) ∧ (y = z ∨ Edge R (p y) (p z))) →
      ∃ q : Perm, (∀ x y z, W (q x) (q y) (q z) = W x y z) ∧
        (∀ x, (q x = 0 ∨ q x = 2) ↔ (x = 0 ∨ x = 2)) ∧
        ∃ (active : Bool) (n : ℤ) (u v w : C → ℤ) (i j : C),
          0 < n ∧ (∑ x, u x) = 0 ∧ (∑ x, v x) = 0 ∧ (∑ x, w x) = 0 ∧
          (0 < P (p (q i)) (p (q j)) ∨ 0 < P (p (q j)) (p (q i))) ∧
          ∀ x y z, (x = y ∨ Edge P (p (q x)) (p (q y))) →
            (x = z ∨ Edge Q (p (q x)) (p (q z))) →
            (y = z ∨ Edge R (p (q y)) (p (q z))) →
            let e := n * (W x y z + (if active then 36 else -18)) + u x + v y + w z
            (active = true → x ≠ y → (x = 0 ∨ x = 2) → (y = 0 ∨ y = 2) → z = 0 ∨ z = 2) ∧
            0 ≤ e ∧ (e = 0 → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i))) :
    False := by
  let F (l : Slot) := ∑ x, ∑ y, ∑ z, (W x y z : ℝ) * m.t l (p x) (p y) (p z)
  have pick : ∃ i j : C, (i = 0 ∨ i = 2) ∧ (j = 0 ∨ j = 2) ∧ i ≠ j ∧ 0 < P (p i) (p j) := by
    rcases L2a_aux4 bridge with e|e
    · exact ⟨0,2,Or.inl rfl,Or.inr rfl,by decide,e⟩
    exact ⟨2,0,Or.inr rfl,Or.inl rfl,by decide,e⟩
  obtain ⟨i0,j0,h0,h2,ne,bpos⟩ := pick
  let f (l : Slot) := m.t l (p i0) (p j0) (p 0) / P (p i0) (p j0) +
    m.t l (p i0) (p j0) (p 2) / P (p i0) (p j0)
  have fe : ∑ l, m.w l * f l = 1 / 3 := by
    simp only [f,mul_add,Finset.sum_add_distrib,L2a_aux6 h bpos]
    norm_num
  let cost (l : Slot) := F l + (54 * f l - 18) * 6
  have strict (l : Slot) (hl : 0 < m.w l) : 0 < cost l := by
    obtain ⟨⟨hn,-,hb,hd,hc⟩,eq⟩ := h.2.2.1 l hl
    let T := m.t l
    rw [eq] at hc
    change Doubly (xz T) at hb
    change Doubly (yz T) at hd
    have possible (x y : C) (hxy : 0 < P (p x) (p y)) :
        ∃ z, (x = z ∨ Edge (xz T) (p x) (p z)) ∧ (y = z ∨ Edge (yz T) (p y) (p z)) := by
      rw [← eq] at hxy
      obtain ⟨t,-,ht⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun t _ => hn (p x) (p y) t)).mp hxy
      obtain ⟨z,rfl⟩ := p.surjective t
      have b : 0 < xz T (p x) (p z) := ht.trans_le (L2a_aux1 _ (fun y => hn (p x) y (p z)) (p y))
      have c : 0 < yz T (p y) (p z) := ht.trans_le (L2a_aux1 _ (fun x => hn x (p y) (p z)) (p x))
      refine ⟨z,?_,?_⟩
      · by_cases e : x = z
        · exact Or.inl e
        exact Or.inr ⟨p.injective.ne e,add_pos_of_pos_of_nonneg b (hb.1 _ _)⟩
      by_cases e : y = z
      · exact Or.inl e
      exact Or.inr ⟨p.injective.ne e,add_pos_of_pos_of_nonneg c (hd.1 _ _)⟩
    obtain ⟨q,pres,fix,active,n,u,v,w,i,j,hn',hu,hv,hw,live,hbnd⟩ := rule _ _ hc possible
    let r := q.trans p
    let D (x y k : C) := T (r x) (r y) (r k)
    have xyD (x y : C) : ∑ k, D x y k = P (r x) (r y) := by
      rw [← eq]; exact r.sum_comp (T (r x) (r y))
    have tx (x : C) : ∑ y, ∑ k, D x y k = 1 := by
      simp_rw [xyD]; exact (r.sum_comp (P (r x))).trans (hp.2.1 _)
    have ty (y : C) : ∑ x, ∑ k, D x y k = 1 := by
      simp_rw [xyD]
      exact (r.sum_comp (fun t => P t (r y))).trans (hp.2.2 _)
    have tz (k : C) : ∑ x, ∑ y, D x y k = 1 := by
      have dd (x : C) : ∑ y, D x y k = xz T (r x) (r k) := r.sum_comp (fun t => T (r x) t (r k))
      simp_rw [dd]
      exact (r.sum_comp (fun t => xz T t (r k))).trans (hb.2.2 _)
    have bounds (x y z : C) (h : 0 < D x y z) :
        (x = y ∨ Edge P (r x) (r y)) ∧ (x = z ∨ Edge (xz T) (r x) (r z)) ∧
        (y = z ∨ Edge (yz T) (r y) (r z)) := by
      have a : 0 < P (r x) (r y) := by
        rw [← eq]; exact h.trans_le (L2a_aux1 _ (hn (r x) (r y)) (r z))
      have b : 0 < xz T (r x) (r z) := h.trans_le (L2a_aux1 _ (fun y => hn (r x) y (r z)) (r y))
      have c : 0 < yz T (r y) (r z) := h.trans_le (L2a_aux1 _ (fun x => hn x (r y) (r z)) (r x))
      refine ⟨?_,?_,?_⟩
      · by_cases e : x = y
        · exact Or.inl e
        exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg a (hp.1 _ _)⟩
      · by_cases e : x = z
        · exact Or.inl e
        exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg b (hb.1 _ _)⟩
      by_cases e : y = z
      · exact Or.inl e
      exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg c (hd.1 _ _)⟩
    let delta : ℤ := if active then 36 else -18
    have lo : (delta : ℝ) ≤ 54 * f l - 18 := by
      unfold delta
      split
      · rename_i act
        obtain ⟨x,hx⟩ := q.surjective i0
        obtain ⟨y,hy⟩ := q.surjective j0
        have rest (k : C) (h1 : k ≠ 0) (h3 : k ≠ 2) : T (p i0) (p j0) (p k) = 0 := by
          apply le_antisymm _ (hn _ _ _)
          apply not_lt.mp
          intro pos
          obtain ⟨z,rfl⟩ := q.surjective k
          rw [← hx,← hy] at pos
          obtain ⟨a,b,c⟩ := bounds x y z pos
          have hk := (hbnd x y z a b c).1 act (fun he => ne (hx.symm.trans ((congrArg q he).trans hy)))
            ((fix _).mp (by rw [hx]; exact h0)) ((fix _).mp (by rw [hy]; exact h2))
          exact ((fix _).mpr hk).elim h1 h3
        have he : ∑ k, T (p i0) (p j0) (p k) = P (p i0) (p j0) := by
          rw [← eq]; exact Equiv.sum_comp p (T (p i0) (p j0))
        rw [Fin.sum_univ_six,rest 1 (by decide) (by decide),rest 3 (by decide) (by decide),
            rest 4 (by decide) (by decide),rest 5 (by decide) (by decide)] at he
        simp only [add_zero] at he
        have feq : f l = 1 := by unfold f; rw [← add_div,he,div_self bpos.ne']
        rw [feq]
        norm_num
      have fn : 0 ≤ f l := add_nonneg (div_nonneg (hn _ _ _) bpos.le) (div_nonneg (hn _ _ _) bpos.le)
      norm_num
      linarith
    let V (x y z : C) := W x y z + delta
    have non (x y z : C) (h : 0 < D x y z) : 0 ≤ n * V x y z + u x + v y + w z := by
      obtain ⟨a,b,c⟩ := bounds x y z h
      exact (hbnd x y z a b c).2.1
    have eqs : (∑ x, ∑ y, ∑ z, (W x y z : ℝ) * D x y z) = F l := by
      let A (x y z : C) := (W x y z : ℝ) * T (p x) (p y) (p z)
      have e1 (x y : C) : ∑ z, (W x y z : ℝ) * D x y z = ∑ z, A (q x) (q y) z := by
        rw [← Equiv.sum_comp q (A (q x) (q y))]
        apply Finset.sum_congr rfl
        intro z _
        unfold A
        rw [show W (q x) (q y) (q z) = W x y z from pres x y z]
        rfl
      have e2 (x : C) : (∑ y, ∑ z, A (q x) (q y) z) = ∑ y, ∑ z, A (q x) y z :=
        Equiv.sum_comp q (fun y => ∑ z, A (q x) y z)
      simp_rw [e1,e2]
      exact Equiv.sum_comp q (fun x => ∑ y, ∑ z, A x y z)
    have es : (∑ x, ∑ y, ∑ z, (V x y z : ℝ) * D x y z) = F l + (delta : ℝ) * 6 := by
      simp only [V,Int.cast_add,add_mul,Finset.sum_add_distrib,eqs,← Finset.mul_sum,tx]
      norm_num [C]
    have dh := L2a_aux14 D (fun x y z => hn _ _ _) tx ty tz V n u v w hu hv hw non
    dsimp only at dh
    rw [es] at dh
    apply lt_of_lt_of_le _ (show F l + (delta : ℝ) * 6 ≤ cost l by unfold cost; linarith)
    apply (mul_pos_iff_of_pos_left (Int.cast_pos.mpr hn' : (0 : ℝ) < n)).mp
    refine lt_of_le_of_ne dh.1 ?_
    intro hh
    have get (x y : C) (hxy : 0 < P (r x) (r y)) :
        ¬ (x = i ∧ y = j ∨ x = j ∧ y = i) := by
      rw [← xyD] at hxy
      obtain ⟨z,-,pos⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun z _ => show 0 ≤ D x y z from hn _ _ _)).mp hxy
      obtain ⟨a,b,c⟩ := bounds _ _ _ pos
      exact (hbnd x y z a b c).2.2 (dh.2 hh.symm x y z pos)
    rcases live with e|e
    · exact get i j e (Or.inl ⟨rfl,rfl⟩)
    exact get j i e (Or.inr ⟨rfl,rfl⟩)
  have eq (x y z : C) : (∑ i, m.w i * ((W x y z : ℝ) * m.t i (p x) (p y) (p z))) =
      W x y z * (P (p x) (p y) / 6) := by
    rw [← h.2.2.2 (p x) (p y) (p z), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have ev (x y : C) : (∑ i, ∑ z, m.w i * ((W x y z : ℝ) * m.t i (p x) (p y) (p z))) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [eq]
    rw [← Finset.sum_mul,← Int.cast_sum, zero,Int.cast_zero,zero_mul]
  have ev' (x : C) : (∑ i, ∑ y, ∑ z, m.w i * ((W x y z : ℝ) * m.t i (p x) (p y) (p z))) = 0 := by
    rw [Finset.sum_comm]
    simp [ev]
  have total : ∑ i, m.w i * F i = 0 := by
    simp only [F,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [ev']
  have pos : 0 < ∑ l, m.w l := by rw [h.2.1]; norm_num
  obtain ⟨l,-,hl⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => h.1 i)).mp pos
  have cp : 0 < ∑ i, m.w i * cost i := by
    apply (Finset.sum_pos_iff_of_nonneg ?_).mpr
    · exact ⟨l,Finset.mem_univ _,mul_pos hl (strict l hl)⟩
    intro i _
    rcases (h.1 i).eq_or_lt with he|he
    · rw [← he,zero_mul]
    exact mul_nonneg he.le (strict i he).le
  have eqn (i : Slot) : m.w i * cost i = m.w i * F i + 324 * (m.w i * f i) - 108 * m.w i := by
    unfold cost; ring
  simp_rw [eqn] at cp
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,total,← Finset.mul_sum,← Finset.mul_sum,
      fe,h.2.1] at cp
  norm_num at cp

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 250000 in
theorem L2a_aux59 (gw g mw pw : ℕ) (group blocks : List ℕ) :
  let a := 5907
  let c := 5907
  let t := 0
  let active (b : ℕ) := b.testBit 36
  let adj (b : ℕ) (x y : C) :=
    decide (x ≠ y) && b.testBit (bitIndex (min x y) (max x y))
  let A := adj a
  let F := adj c
  let coord (n : ℕ) (i : ℕ) := (⟨((n >>> i) % 8) % 6,Nat.mod_lt _ (by decide)⟩ : C)
  let perm (n : ℕ) (i : C) := coord n (3*i.val)
  let get (n s i : ℕ) : ℤ := (((n >>> i) % (2^s) : ℕ) : ℤ) - ↑(2^(s-1) : ℕ)
  let W (x y z : C) := get g gw (gw * (6 * (x.val + y.val*(y.val+1)/2) + z.val))
  let val (x y z : C) := W (min x y) (max x y) z
  let ba (b : ℕ) := b % 32768
  let bd (b : ℕ) := (b >>> 15) % 32768
  let bi (b : ℕ) := coord b 30
  let bj (b : ℕ) := coord b 33
  let bm (b : ℕ) := ((((b >>> 37) % (2^mw)) + 1 : ℕ) : ℤ)
  let raw (b r s : ℕ) := get b pw (37+mw+pw*(r*5+s))
  let bu (b r : ℕ) (i : C) := if i = 5 then
      -(raw b r 0 + raw b r 1 + raw b r 2 + raw b r 3 + raw b r 4) else raw b r i.val
  let all (f : C → Bool) := f 0 && f 1 && f 2 && f 3 && f 4 && f 5
  let valid (n : ℕ) :=
    let q := perm n
    all fun x => all fun y =>
      decide (q x = q y → x = y) &&
      decide (A (q x) (q y) = A x y ∧ F (q x) (q y) = F x y) &&
      (if x ≤ y then all fun z => decide (val (q x) (q y) (q z) = val x y z) else true)
  let accepted (b : ℕ) :=
    let i := bi b
    let j := bj b
    decide (A i j = true ∨ (i = j ∧ t ≠ 0)) &&
      all fun x => all fun y =>
        if x = y ∨ F x y = true then
          all fun k =>
            if (x = k ∨ adj (ba b) x k = true) ∧ (y = k ∨ adj (bd b) y k = true) then
              let e := bm b * (val x y k + (if active b then 36 else -18)) + bu b 0 x + bu b 1 y + bu b 2 k
              decide ((active b = true → x ≠ y → (x = 0 ∨ x = 2) → (y = 0 ∨ y = 2) → k = 0 ∨ k = 2) ∧ 0 ≤ e ∧ (e = 0 → (i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧
                (i = j → x ≠ y)))
            else true
        else true
  let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
  let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
  let U := 2^32768-1
  let X (b : ℕ) := (U / (2^(2^b*2)-1)) * ((2^(2^b)-1) * 2^(2^b))
  let B (x y : C) := X (bitIndex (min x y) (max x y))
  let ban (v w : C) := ex fun x => ex fun y =>
    if x < y && A x y then ex fun r => ex fun s =>
      if r < s && x != r && x != s && y != r && y != s &&
          x != v && x != w && y != v && y != w &&
          r != v && r != w && s != v && s != w then B r s
      else 0
    else 0

  let one (x y k : C) := (if x = k then U else B x k) &&&
    (if y = k then U else U ^^^ ban y k)
  let ok := al fun x => al fun y =>
    if x < y && A x y then ex (one x y) ||| ex (one y x) else U
  let covers (q : C → C) (v d : ℕ) :=
    L2a_aux18 v U (fun x y => U ^^^ B (q x) (q y)) &&&
    L2a_aux18 d U (fun x y => ban (q x) (q y))
  let matchPair (n b : ℕ) :=
    covers (perm n) (ba b) (bd b) ||| covers (perm n) (bd b) (ba b)
  let hit := blocks.foldr (fun b r => group.foldr (fun n s => matchPair n b ||| s) 0 ||| r) 0
  ((∀ x y, val x y 0 + val x y 1 + val x y 2 + val x y 3 + val x y 4 + val x y 5 = 0) ∧
    group.all valid = true ∧
    group.all (fun n => decide (∀ x, (perm n x = 0 ∨ perm n x = 2) ↔ (x = 0 ∨ x = 2))) = true ∧
    blocks.all accepted = true ∧ (U ^^^ ok ||| hit) = U) →
    ∀ {P : PairTable} {m : Mix}, Doubly P → Fits {Q | Doubly Q} P m →
      ∀ p : Perm, (∀ x y, A x y = true → Edge P (p x) (p y)) →
        (∀ x y, Edge P (p x) (p y) → F x y = true) →
        (t ≠ 0 → ∃ x, 0 < P x x) → False := by
  intro a c t active adj A F coord perm get W val ba bd bi bj bm raw bu all valid accepted
    ex al U X B ban one ok covers matchPair hit htest P m hp h p low upp loop
  obtain ⟨hz,hg,hfix,ha,hc⟩ := htest
  have zero (x y : C) : ∑ z, val x y z = 0 := by rw [Fin.sum_univ_six]; exact hz x y
  have sym (x y z : C) : val y x z = val x y z := by
    unfold val; rw [min_comm y x,max_comm y x]
  apply L2a_aux58 hp h p val zero (low 0 2 (by decide +kernel))
  intro Q R comp fits
  obtain ⟨z,hu,hz',both,right⟩ := L2a_aux49 p A low comp fits
  change U.testBit z = true at hu
  change ok.testBit z = true at hz'
  change ∀ x y, Edge Q (p x) (p y) → (B x y).testBit z = true at both
  change ∀ x y, Edge R (p x) (p y) → (ban x y).testBit z = true → False at right
  have hi := hu
  rw [← hc,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_xor,hu,hz'] at hi
  have hi' : hit.testBit z = true := hi.resolve_left (by decide)
  obtain ⟨b,hb,hitb⟩ := L2a_aux12 blocks
    (fun b => group.foldr (fun n s => matchPair n b ||| s) 0) hi'
  obtain ⟨l,hl,hitl⟩ := L2a_aux12 group (fun n => matchPair n b) hitb
  have every (f : C → Bool) (e : all f = true) (x : C) : f x = true := by
    simp only [all,Bool.and_eq_true] at e
    obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := e
    fin_cases x <;> assumption
  have hg' := List.all_eq_true.mp hg l hl
  have ha' := List.all_eq_true.mp ha b hb
  let f (x y : C) :=
    decide (perm l x = perm l y → x = y) &&
      decide (A (perm l x) (perm l y) = A x y ∧ F (perm l x) (perm l y) = F x y) &&
      (if x ≤ y then all fun z => decide (val (perm l x) (perm l y) (perm l z) = val x y z) else true)
  have ff (x y : C) : f x y = true :=
    every (f x) (every (fun x => all (f x)) hg' x) y
  simp only [f,Bool.and_eq_true,decide_eq_true_eq] at ff
  have inj (x y : C) := (ff x y).1.1
  have aut (x y : C) := (ff x y).1.2
  have ordered (x y z : C) (he : x ≤ y) : val (perm l x) (perm l y) (perm l z) = val x y z := by
    have hh := (ff x y).2
    rw [if_pos he] at hh
    exact of_decide_eq_true (every (fun z => decide (val (perm l x) (perm l y) (perm l z) = val x y z)) hh z)
  have pres (x y z : C) : val (perm l x) (perm l y) (perm l z) = val x y z := by
    rcases le_total x y with le|le
    · exact ordered x y z le
    rw [sym (perm l y) (perm l x),sym y x]
    exact ordered y x z le
  unfold accepted at ha'
  rw [Bool.and_eq_true,decide_eq_true_eq] at ha'
  obtain ⟨key,full⟩ := ha'
  let cell (x y k : C) :=
    if (x = k ∨ adj (ba b) x k = true) ∧ (y = k ∨ adj (bd b) y k = true) then
      let i := bi b
      let j := bj b
      let e := bm b * (val x y k + (if active b then 36 else -18)) + bu b 0 x + bu b 1 y + bu b 2 k
      decide ((active b = true → x ≠ y → (x = 0 ∨ x = 2) → (y = 0 ∨ y = 2) → k = 0 ∨ k = 2) ∧ 0 ≤ e ∧ (e = 0 → (i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧
        (i = j → x ≠ y)))
    else true
  let row (x y : C) := if x = y ∨ F x y = true then all (cell x y) else true
  have bounds (x y : C) (e : x = y ∨ F x y = true) (k : C)
      (e1 : x = k ∨ adj (ba b) x k = true) (e2 : y = k ∨ adj (bd b) y k = true) :
      let i := bi b
      let j := bj b
      let v := bm b * (val x y k + (if active b then 36 else -18)) + bu b 0 x + bu b 1 y + bu b 2 k
      (active b = true → x ≠ y → (x = 0 ∨ x = 2) → (y = 0 ∨ y = 2) → k = 0 ∨ k = 2) ∧ 0 ≤ v ∧ (v = 0 → (i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧
        (i = j → x ≠ y)) := by
    have hxy := every (row x) (every (fun x => all (row x)) full x) y
    unfold row at hxy
    rw [if_pos e] at hxy
    have ht := every (cell x y) hxy k
    unfold cell at ht
    rw [if_pos (And.intro e1 e2)] at ht
    exact of_decide_eq_true ht
  let q : Perm := Equiv.ofBijective (perm l) (Finite.injective_iff_bijective.mp inj)
  let r := q.trans p
  let i := bi b
  let j := bj b
  let n := bm b
  let u := bu b 0
  let v := bu b 1
  let w := bu b 2
  have sn (s : ℕ) : ∑ x, bu b s x = 0 := by
    rw [Fin.sum_univ_six]
    change raw b s 0 + raw b s 1 + raw b s 2 + raw b s 3 + raw b s 4 +
      -(raw b s 0 + raw b s 1 + raw b s 2 + raw b s 3 + raw b s 4) = 0
    exact add_neg_cancel _
  have hn : 0 < n := by unfold n bm; exact Int.ofNat_lt.mpr (Nat.zero_lt_succ _)
  have edge {x y : C} (e : x = y ∨ Edge P (r x) (r y)) : x = y ∨ F x y = true := by
    refine e.imp_right fun h' => ?_
    rw [← (aut x y).2]
    exact upp _ _ h'
  have choose : ∃ i' j', (0 < P (r i') (r j') ∨ 0 < P (r j') (r i')) ∧
      ∀ x y, ((i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧ (i = j → x ≠ y)) →
        ¬ (x = i' ∧ y = j' ∨ x = j' ∧ y = i') := by
    rcases key with e|⟨he,ht⟩
    · have live := low (q i) (q j) (by exact (aut i j).1.trans e)
      have ne : i ≠ j := fun eq => live.1 (congrArg (fun x => p (q x)) eq)
      exact ⟨i,j,L2a_aux4 live,fun _ _ h' => h'.1 ne⟩
    obtain ⟨d,hd⟩ := loop ht
    obtain ⟨k,rfl⟩ := r.surjective d
    refine ⟨k,k,Or.inl hd,?_⟩
    intro x y hy hh
    apply hy.2 he
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  obtain ⟨i',j',live,avoid⟩ := choose
  have sup (a d : ℕ) (cover : (covers (perm l) a d).testBit z = true) :
      (∀ x k, (x = k ∨ Edge Q (r x) (r k)) → x = k ∨ adj a x k = true) ∧
      (∀ y k, (y = k ∨ Edge R (r y) (r k)) → y = k ∨ adj d y k = true) := by
    have hold (x y : C) (hxy : x < y) :
        (Edge Q (p (q x)) (p (q y)) → adj a x y = true) ∧
        (Edge R (p (q x)) (p (q y)) → adj d x y = true) := by
      have hy : (L2a_aux18 a U (fun i j => U ^^^ B (q i) (q j)) &&&
        L2a_aux18 d U (fun i j => ban (q i) (q j))).testBit z = true := cover
      rw [Nat.testBit_and, Bool.and_eq_true] at hy
      have hA := L2a_aux19 _ _ _ _ hy.1 x y hxy
      have hD := L2a_aux19 _ _ _ _ hy.2 x y hxy
      change (if adj a x y then U else U ^^^ B (q x) (q y)).testBit z = true at hA
      change (if adj d x y then U else ban (q x) (q y)).testBit z = true at hD
      constructor
      · intro he
        by_contra hn
        rw [if_neg hn,Nat.testBit_xor,hu,both _ _ he] at hA
        contradiction
      intro he
      by_contra hn
      rw [if_neg hn] at hD
      exact right _ _ he hD
    have sym (b : ℕ) (x y : C) : adj b x y = adj b y x := by
      unfold adj; rw [min_comm x y,max_comm x y]; simp only [ne_comm]
    constructor
    · intro x k hh
      rcases hh with e|e
      · exact Or.inl e
      right
      rcases lt_or_gt_of_ne (show x ≠ k from fun eq => e.1 (congrArg r eq)) with h|h
      · exact (hold _ _ h).1 e
      rw [sym]; exact (hold _ _ h).1 (L2a_aux3 e)
    intro y k hh
    rcases hh with e|e
    · exact Or.inl e
    right
    rcases lt_or_gt_of_ne (show y ≠ k from fun eq => e.1 (congrArg r eq)) with h|h
    · exact (hold _ _ h).2 e
    rw [sym]; exact (hold _ _ h).2 (L2a_aux3 e)
  have fix : ∀ x, (perm l x = 0 ∨ perm l x = 2) ↔ (x = 0 ∨ x = 2) :=
    of_decide_eq_true (List.all_eq_true.mp hfix l hl)
  refine ⟨q,pres,fix,active b,?_⟩
  unfold matchPair at hitl
  rw [Nat.testBit_or,Bool.or_eq_true] at hitl
  rcases hitl with cov|cov
  · refine ⟨n,u,v,w,i',j',hn,sn 0,sn 1,sn 2,live,?_⟩
    intro x y k e1 e2 e3
    obtain ⟨eQ,eR⟩ := sup _ _ cov
    obtain ⟨imp,nn,eq⟩ := bounds x y (edge e1) k (eQ x k e2) (eR y k e3)
    exact ⟨imp,nn,fun h0 => avoid x y (eq h0)⟩
  refine ⟨n,v,u,w,i',j',hn,sn 1,sn 0,sn 2,live,?_⟩
  intro x y k e1 e2 e3
  obtain ⟨eQ,eR⟩ := sup _ _ cov
  have e : y = x ∨ Edge P (r y) (r x) := e1.imp Eq.symm L2a_aux3
  have hh := bounds y x (edge e) k (eR y k e3) (eQ x k e2)
  dsimp only at hh ⊢
  rw [sym x y,add_right_comm (bm b * (val x y k + (if active b then 36 else -18)))] at hh
  refine ⟨fun h he hx hy => hh.1 h he.symm hy hx,hh.2.1,?_⟩
  intro he hh'
  apply avoid y x (hh.2.2 he)
  exact hh'.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm)

def L2a_aux60 := L2a_aux41 103 15871 0 8 0xf26a68686a6a808080808080acac6a6a6a6aacac6a6a6a6af36969696969f369696969696af268686a6aacac6a6a6a6aacac6a6a6a6a69f36969696969f3696969696a6aba9a6c6c8080808080807171b97777777171b97777776a6a9aba6c6c717177b97777717177b977778080808080807c7c82828282808080808080 5 12
def L2a_aux61 : {s : List ℕ // s.all L2a_aux60 = true} :=
  ⟨[0xfc7122fc6fc6fc708105108cf7eea6ee2ee303f189194247fff8001,0xf551c51c4f0cf0d26af22f22eb705b352cdacdb23f3e2522bff8089,0xe71020fc11a11a0ff6ff6ff7015014eeeeeeeef2252242221ff8199,0x1001001001001001002ffefff001000fab02b02b02d02c021fff8267,0x114f10710710710700cff4ff500100100eff6ff7003002520bff82ef,0xe41051051171170f8af8af8b0f90e0f8af8af8b0f90e02401ff83ff,0xfeafeb06efeafeb089001001003002fbefbb04b041040022f778401,0xf9301701701701700901d01d01f01effaf5b0930110100225778511,0xff0fe5074fe4fe501b017017019018fa302f02f031030020f778667,0xfccfc10c8ff0ff101503502902b02af3d03502902b02a0205778777,0xfe2faf04f021020ffcfed068fdafdb007006fe30070060427338c01,0xe7cf6d4c4f6cf6ce2f1cb14704b04ae2f1cb14704b04a5207338e67], by decide +kernel⟩
def L2a_aux62 : {s : List ℕ // s.all L2a_aux60 = true} :=
  ⟨[0x104cfbcfbd04104105afd2fd2fd4fd509f017017019018022b779489,0x10e6fd2fd2fd2fd303102d02d02f02f02efa6fa702d02c0221779599,0x1008ffcffcffcffd03302f02f031031002ffefff001000020b7796ef,0xf7d001085001000fa302f02f031030fff08b006ffcffc0233339801,0xfd905d05cfccfccfa302f02f031030fa302f02f0310300213339a67,0x101d01101d011010ffb00300300500501af930170190180223339c89,0x1001001001001001002ffefff00100102efa6fa702d02c022133bd99,0x1a46df2df2df2df36187187193a94992b70170172e73d7722accc089,0x1209035154f08f090aaed6ff701500917afa6e870e50f0246a44d489], by decide +kernel⟩
def L2a_aux63 := (L2a_aux61.val ++ L2a_aux62.val)
theorem L2a_aux64 : L2a_aux63.all L2a_aux60 = true := (L2a_aux17 L2a_aux61.property L2a_aux62.property)

def L2a_aux65 := L2a_aux41 103 32359 0 11 0x35a324660cc1f23e481d03a0740e7c8f9266bd77aef5debbd799af5debbd77aef5e004008010020040080100200400801001926b4660cc1f23e47af335ebbd77aef5debccd7aef5debbd78010020040080100200400801002004007dcfba36424794f29f73ee849091f73ee8ad15a4931e7a4f4a2b456924c79e93d27dcfba1246c794f2a2b45663d249e93d28ad1598f4927a4f49fc3f8730e62384707f0fe1cc3988e11c1fc3f8730e6238470 3 13
def L2a_aux66 : {s : List ℕ // s.all L2a_aux65 = true} :=
  ⟨[0x2001000800400200102e7f0bf85ee6ffd7a93fedff704d853823fff8001,0x1a52d29e1db895c4bce46a73bf99d0ce8ac1cc04b3f61fb0fd42bff8089,0x1f9eefd7e7c32e196fa68d23fd1f1cf8e81bc0ddb6b0d3869d421ff8199,0x19c929c94e4202100ed18d24691f16f8b83cc4aa254f11788a41fff8267,0x1eb536ea1d45aa2d4f837dbbede0c71297c1beddf6f063894b20bff82ef,0x1c7d0b485a443a21cf877ca3e521cb0e57c3be51f290e58728401ff83ff,0x253f28194fb5adad749285442a1958e146d7b6bddf3349a58d22f778401,0x208ef99823c11e08f0de89646f1af0ee07c1be0e19afa1884d225778511,0x1cdb0dd8f5c0be05efeb817c735feaff57e540e23acffe7ff140f778667,0x1d590268be4322190f937d0454201500a786bf3a1e903881c0605778777,0x1fb6fdb85cbf6dfb707d7fa4199eacf567cd40f5fa305f82f8427338c01,0x1d2911088841720b8fe0811c2fdf5efaf7f0408e17efaf7d78207338e67], by decide +kernel⟩
def L2a_aux67 : {s : List ℕ // s.all L2a_aux65 = true} :=
  ⟨[0x20c8fec7f63fb1fd90cd8134099ef8fb880bc04a025028832022b779489,0x226efcf7e7bf3df9f0f588e4471e00ec47c840d606b05980ea221779599,0x1d311208903c11e091b18ec47625431c97cfbf19f8d08f7dba20b7796ef,0x1fa2fd17e8c17a0bd04b87843c1d30ef27dd417e0befba80a2233339801,0x1ae924e927445a064e5e8e3c71deeaf7572f471e38ef757baa413339a67,0x1fc903281940ca0650c580f4079ee8f567ecc0420210268040423339c89,0x1e2efbc7de3ef1f78e5789cc4e5e76ec37c340ae05706d818a22133bd99,0x2736f308ee3a75d3b1ad7c1335a30d186964402a014e8d746a62accc089,0x2147025812bdc5ee30507d4bea600300182dbf19f8d01e80f042a44d489], by decide +kernel⟩
def L2a_aux68 := (L2a_aux66.val ++ L2a_aux67.val)
theorem L2a_aux69 : L2a_aux68.all L2a_aux65 = true := (L2a_aux17 L2a_aux66.property L2a_aux67.property)

def L2a_aux70 := L2a_aux41 31 32767 0 10 0xdc18d6358d6365c85e177a5e97a61785de985de97a61785de97a6177a61785de97a5e985e17ae1c4711c471238637706358d6365c7a61785de97a6177a6177a6177a6177a6177a5e985e17712b8711c4712386358ddc18d6365c7a5e985e177a6177a5e985de985e17711c4ae1c4712386358d637706365c7a5e97a61785e17711c4712b8712386358d6358ddc25c711c4711c4ae238802008020080200 4 13
def L2a_aux71 : {s : List ℕ // s.all L2a_aux70 = true} :=
  ⟨[0x40020010008004001feaff57fabfd606ef817c0be05f0327b523fff801f,0x3885c4323b91dc49de78eb28dc46e1fe0f9d7cebe75f3b1ef5207ff803f,0x2c9a229114a284cf1a6ef5f7afd53630ef03781bc0e1433535201ff807f,0x31b18d8c6cd99cc7600ad596acd6ea46cf2d718b8c69c515ee400ff81ff,0x254a65b32d996cf55cc3245784c14e676e9974cc75611737382013f827f,0x40ba17102e81743f5f77045822beee228fd282e3f49fa512b220a3f829f,0x3fa5fd3045822c171fd2fe980bc05e0b8fe97f4c05e02f05c02023f82bf], by decide +kernel⟩
def L2a_aux72 := L2a_aux71.val
theorem L2a_aux73 : L2a_aux72.all L2a_aux70 = true := L2a_aux71.property

def L2a_aux74 := L2a_aux41 15 26895 0 10 0xe89926499264a16802008020080200802008020080200802008020080200802008020080200802008020080200223ac7a9ea7aa0e8020080200802008020080200802008020080200802004bf7575dd775dd7221eaeb1ea7aa0e8020080200802008020080200802004bdd7dd5d775dd7221ea7abac7aa0e8020080200802004bdd775f7575dd7221ea7a9eaeb20e4bdd775dd7dd5d790a4290a42908b6 4 14
def L2a_aux75 : {s : List ℕ // s.all L2a_aux74 = true} :=
  ⟨[0x1eec7bb1eec7bb22287b79ede852dede7f95ede7b7a14b7b7a321123fff801f,0x1eec7cd208a81e208a7ef5fe17fcdff38235fab7e1dfab7e661d1020fff803f,0x1e9e7a79e9e876a1da7d95f657d960cd83cdeed7bb5eed83063b7140bff80ff,0x1e2a78a9e2a859a1667ad5eb57ad6131828dfc97f25fc97c261b71234ff811f,0x197865e21648cb232c7505d417a464b5898df3f7cfdec77b1e4615204ff813f,0x1e6a79a9e6a87ba1a67d35f4d7d3610f8685ef17bc5ef182ce1451200ff81ff,0x1f157c55f1582ce0b37f09ef37bce0a2845df7d813204c7afe0d202147f831f,0x1e0e783a0de837a14a7d35f4d7d36001890df4d7d360017d3624316047f873f,0x1b9c6e71d1c74725506c85be987561d5808df3b800ddbb76ee43d52349f891f,0x1d62758a09e827a09e7ecdfb37f5dfd78475f937e4dfb77ede0fd12049f893f,0x16825a0999a666ad2663250dd82d60b5b2ad94d84e516184e6d2fd2109f895f,0x2042810a042810a0427fa9fea7fa9fea8211fea7fa9fea7faa084020b7f96ff], by decide +kernel⟩
def L2a_aux76 : {s : List ℕ // s.all L2a_aux74 = true} :=
  ⟨[0x110a72498f663daf9a5b0c9137eddfb7ca460cb9a3cfeb3faf17dd2301f991f,0x1e7279c9e7279ca1ae7ccdf337ccdf338365f337ccdf337cce0d912348fe91f], by decide +kernel⟩
def L2a_aux77 := (L2a_aux75.val ++ L2a_aux76.val)
theorem L2a_aux78 : L2a_aux77.all L2a_aux74 = true := (L2a_aux17 L2a_aux75.property L2a_aux76.property)

def L2a_aux79 := L2a_aux41 239 32495 0 12 0xcd168d68d68d7c47c48d27e27e27e27c47c48d27e27e27e27c47c48d27e27e27e27c47c480080080080080080080080080080080080077ca9477c77c77c77c7c48788787c47c47c47c48787c48787c47c47a69c27a67a67a67a67a69c27a67a67a67a677c77ca9477c77c77c7c47c48788787c47c47a67a69c27a67a67a67a67a69c27a67a67a677c77c77ca9477c77c7a67a67a69c27a67a67a67a67a69c27a67a68008008008008008006a26a26a26a2abcabc800800800800800800 5 15
def L2a_aux80 : {s : List ℕ // s.all L2a_aux79 = true} :=
  ⟨[0x1fbf3f7e7d9506e20dc3fbf7f7f06f5fdfbe1b7fa6ff4e043bfd3805a123fff8001,0x22bc45788af0d441a884ac58a6f567dda6bb4d5f62a88f4facfa39f46b40fff8023,0x205d426a84d53896712bcec82f705ee3e03b727326f1c9e39502287a8860bff80ef,0x1e2041e0788107820f03e257c4af895fe4c23f80e6eb4e039c0af864a1234ff8111,0x1f153e2a81b903ea07d3f7d7efaff16027c1757f8aff15fe2bfe382120204ff8133,0x1edf3dbe7b7d12122423dcf7d4efa9e2cbc17d7e72f985f30c4df818a2800ff81ff,0x1fbcc195832afc7df8fc0238137026dfe4bfc97ee8fdd1fba41188230021f778201,0x203c3f107e2101e203c3f337e66fcce06bc131765b0336066c10982c61214778311,0x1fcbbf978762fe5dfcbc0dc81b90372005400a7e2afc5605cc05f80be020f778623,0x1f0abe158eaefc8df91c03d807b03360c3c1877a74f4ea08c41ae835c1204778733,0x162f4584ec10e419c8336713a9771a652ed0395d92bb26af6e6f76d831407998823,0x1748597a7d18bfe17fc37cd5cf33b458bfca99880e6475d6ede898adeb834998911], by decide +kernel⟩
def L2a_aux81 : {s : List ℕ // s.all L2a_aux79 = true} :=
  ⟨[0x1f473e8e9fcceef9ddf3cdb79b70cbe110c22179b6f36e197c22184422847118e23,0x21c7438e871d0e3a1c73f417e82fd05f4cc4637e82fd05fa0be9988c6320b7796ef,0x2002c0057fcf0016002c023804704c5fc6be437ec0fd8200a406e83700630119911,0x2013426f925e8bf917f326d5be0d2c26b0cd61695ac0c14b84fa19f43763488e911], by decide +kernel⟩
def L2a_aux82 := (L2a_aux80.val ++ L2a_aux81.val)
theorem L2a_aux83 : L2a_aux82.all L2a_aux79 = true := (L2a_aux17 L2a_aux80.property L2a_aux81.property)

def L2a_aux84 := L2a_aux41 4060 4060 1 2 0xfd5aaaaaaaaaaaaaaafd5aaaaaaaaaaaafd5aaaaaaaaa57faaaaaa57faaa57f 4 5
def L2a_aux85 : {s : List ℕ // s.all L2a_aux84 = true} :=
  ⟨[0x4210842108421084210003fff8000,0x35ad6fdce73b4f7bdf5b8b81f801c,0x42108421084210842100007ff8023,0x366d6e5d473a8f7bdf5b6013f8027,0x35ad6fdef7beae739dab8401f803f,0x3e6f7c6108420f9bdf1367813825c,0x42108421084210842100038118fdc], by decide +kernel⟩
def L2a_aux86 := L2a_aux85.val
theorem L2a_aux87 : L2a_aux86.all L2a_aux84 = true := L2a_aux85.property

def L2a_aux88 := L2a_aux41 39 12351 0 16 0xf52296ae3afe37d437d4c98a800080008000800080008000a1e19bab636563a163a197cd800080008000800080008000800080008000800080008000bdbb9aed5d615d9d5d9d8ebd96aef5223afe37d437d4c98a9baba1e1636563a163a197cd8000800080008000800080008000800080008000800080009aedbdbb5d615d9d5d9d8ebd73e473e492988f6e8f6e66c4800080008000800080008000800080008000800080008000847e847e8988865e865e60c06be26be283caa00880a083ca779a779a83ca849c849c83ca77d777d7878b85ba8281808c6be26be283ca80a0a00883ca77d777d7878b828185ba808c800080008000800080008000 6 21
def L2a_aux89 : {s : List ℕ // s.all L2a_aux88 = true} :=
  ⟨[0xfd0657e832c0effe02a5f03da38105f400651feea8fd0847fa8c3fa91609026fea457f522c03b64163fff8003,0x103a1584d8bc14b0e0a58705c9b89b6140e311ee9ccf46367b68f3e15adf0ad705e67817dbc38684b42fff800b,0xfeee47f7723f10f1f88790aadc84db8bec1e5fad76fbfed7e4f8bd40fe04217071b982d75c1c74c3427ff801b,0x1092337be11c0a7fe2dfa70491389e4340d6e1ef650fab6482ce83c12be04a130250981d8ec14464542bff808b,0xded0a897fd3cf5ab2d8150360a87879c03ede3aa173f74d93855d04f6d6879ed3f0b8f0a4d910cef223ff809b,0xfde447ef223f9016101d9000437f4f0402a41ff2a5014be809d03f758200929002a18108e4073bc0221ff819b,0xf9a0f827db40a9ca054e5027487f917c115c1fac9cfd64e814cb3ffa81fff7cffea07ff50401708021fff8267,0x1014467fe5c3ff1f1ff8f8ff9527ff903ffc9dffa62ffd318041bbfbeea04187005b3802d9c09b1c020fff826f,0xff5be7ed383f7669fbb3507ee07f6c8bf071203e2301f118127c3e9e3e0a269002b58015ac169100207ff827f,0x1006ba7f9673fc7f2090c101740812d0bff4ea00547004a1803523f68ae00985006c580461c02b18020bff82ef,0xfebc37f3adbfa83608f2f0136b812ffbfe8ca00e0700d15801a13f6a5a018a700dd880da340558c0203ff82ff,0xfb17d7d927bed7c625833008ad7d80c404e4a05a6903958812d93ed09e02f43018e981eb3c0a7041201ff83ff], by decide +kernel⟩
def L2a_aux90 : {s : List ℕ // s.all L2a_aux88 = true} :=
  ⟨[0x1069f37b4bfc0c21e0610f0620182d2d3fefd1ff2f9001748076440310e0eabafc4cd7e662bf822c142b7f848b,0x1046a17ddb4bf9659fcb2d0776184c693fa67a02351011a88144b42892202318ff82f7fc17c0700434237f849b,0xffea27fdb4bfc681fdccf02a857e93a41c3ddf8b86faa5783d03bee721f021105f6d8239d41862004257f851b,0x10049b7f299bfde6605137010cb80792405165fe07b0089d80eb4c041b5fe7b8ffb2e803734068e004217f859b,0x1010227f0473f9a99fcd4d031e28298bbfedf600add0056e80557c15a6e00b23012ac8095640530c120b7f86ef,0x100b867f9cf3fdb21fed9101fae814593ff396008990044c80318c0a2c9ff9cb0044c802264018c402037f86ff,0xfe1b87eac440cae206571001987ed37c03ce2026af0135780a9e3f69be01e7101357809abc054f002057f877f,0x1006297f1adc04192020c9012598141dc04001fce14fe70a8106c3fefedff41b003f6801fb40184406213f8d9b,0xfefa6828003fbe99fdf4cff16880e2fc07d09fef5cff7ae7fcfe3f628e033510141080a08405978063b779003,0x102936869043fb76dfdbb6ff3217f2fe43651def572f77e982abebd0161f165708c68844cc424d482633779013,0xfebfe812223fc85a04810ff2e87edb4c0d381fd334fe99a81d723f0dde02d7101fb480fda408bc80631779113,0xfd1ab82799bfe24dff126ff5698037dc076820040100200806833fbb52039a3004cd80266c08b54041b779267], by decide +kernel⟩
def L2a_aux91 : {s : List ℕ // s.all L2a_aux88 = true} :=
  ⟨[0xf7ae487e2640082200411009dc83551c1590dfcc86fe643800a2be33ae0e3bf0153580a9ac073843213779277,0xfd39e821313fda2a050f8ff75c7f77e4073e6001f3002f78062fbf89220370b003e1802efc02bac0211779377,0x1120cd7fa81c0d2f601c231cd538e645bf6b3604b770126581187c61dd1f2b6cfaae07df1b3f3b80b22b77948b,0x106ce28023c4041b2007110958c8478f3f2351fbd86fd8517f68a429481fd0a9004d3805a2c08020322377949b,0x102da07f9f63fcdd20aec8ffdd080973c07cf5fd54cfeaa6815a2c09835f9b7f018ae807fb4085cc122177959b,0x1049027dcc93f3239f991d097c285dfebf264dfc332fe1997f6d5c4a1f606c2704e198270cc168ac520b7796ef,0xf9e1c7ff3b40858a042c5022347fb95c03669feb2cff596809cf40422e09390fe46c7f2363fbdc80431379913,0xffa1e805cec02d86016c300c3380549c03f75fe7eaff3f580af0c00486004e4ffc0e7fe07400cc00221379d9b,0xf8b038542bc052d60296b018397f8e3410551fe458ff22c7fb643fbf9e097c2fefe77f7f3bfd20c163933b003,0xf9cca818d540c79a062dd0316e804d640dea5fcdf2fe6bd7f3a4c026b206f52fe6f97f35ebf9d24041933b267,0xfd7c882ca63fead1ff568ffb867f2dbc04ed1fef98ff7cc80cdc4037de04141008e480472404018022933b48b,0xfdbe48083cc040f60207b0110f7fc13c00d7dffcbaffe5d804b1c0230e01428fecca7f665402b48042133bd9b], by decide +kernel⟩
def L2a_aux92 : {s : List ℕ // s.all L2a_aux88 = true} :=
  ⟨[0xfd1f48043341ba720dd390738886a93bee7d5fae5efd72f7f551c27ba5f9c2af9e8d7cf46c21f4c562ecdc00b,0x1093d085ace3d6bb20c7290046089711be567df5b32fad99825b6c07d45e9cfb0374b81ba5c3547c522acdc08b,0x102d787e84b40379a01bcd0159081359bfde01ff660ffb3080075404e4e04aa4feb767f5bb3fc4c0062a4dc48b,0xffb0b82e03bfba65fdd3302715816ab408d71fba38fdd1c808dc40029dff3a2ff43b7fa1dc0a35c163a45d003,0xffe8380daebfb9d5fdceb00ab3807c5400a3dfd6a2feb51804c1bffabdfe6f90063280319409190023245d013,0xfef5e813d23f9842022850024e7fcefbfd389ff9e8ffcf480ba1400055fe9c4ffcf47fe7a405d08023045d113,0x10268c803ec400551ff31900ea481e534035cdfd362fe9b17fe6cc0aff9fb03b003e1801f0c05c24042a45d48b], by decide +kernel⟩
def L2a_aux93 := ((L2a_aux89.val ++ L2a_aux90.val) ++ (L2a_aux91.val ++ L2a_aux92.val))
theorem L2a_aux94 : L2a_aux93.all L2a_aux88 = true := (L2a_aux17 (L2a_aux17 L2a_aux89.property L2a_aux90.property) (L2a_aux17 L2a_aux91.property L2a_aux92.property))

def L2a_aux95 := L2a_aux41 2012 2012 1 7 0x2a4080f1c388102040810204081020408102040810204081020408102040810245290720c1810204081020408102040810204081020408102040912291c8306040810204081020408102040810204078e1c548102040810204081020408100e41832294881020408100e418322452 4 9
def L2a_aux96 : {s : List ℕ // s.all L2a_aux95 = true} :=
  ⟨[0x4020100804020100804020100804020100003fff8000,0x4020100804020100804020100804020100000fff8001,0x402010080402010080402010783b760f0780087f800d,0x3d5eaf57acddcae572b96aee472391c98c58381f801c,0x371b8dc6e479eaf57abd66eed76bb5db2f5a081f801d,0x402010080401f8fc8241208fc7e41209040007ff8023,0x3a60ee992c95b11484452410378c0e070350017f8027,0x42210d884422010080402010080402010080007f802f,0x3e1f0f87c441f6fb7db8e62d76bc361b2b28449f8033,0x33198fc814c9badd86b8e92eb75bc5e3575a001f803f,0x41e0f0783c1e010080402010080402010080387780cc,0x402010080402010080402010080402010000389780d0], by decide +kernel⟩
def L2a_aux97 : {s : List ℕ // s.all L2a_aux95 = true} :=
  ⟨[0x402010080402010080402010080402010000089780d1,0x402010080402010080402010783b760f0780381780dc,0x402010080402010080402010783b760f0780081780dd,0x42210d884422010080402010080402010080009780f3,0x3aa051a81409e516913c9e4f49e3d1e8f42607338223,0x3fa26ef7f412010080402010288bb6050220381382dc,0x41e0edd83c1e0f0783c1e0ef28e3c9e51c50081382dd,0x3ddef157bbddf0f88b3e1f0ff7fbfdfeff8607998823,0x3a9d4ea753aa02e380c0602fd7ebddfafd28bc998910,0x3d5eaf57ac35f8fc7e3f228f77bb95cb392a3819891c,0x3f5befd7ec55f2ff7fbfe16ec763b1d94c280819891d,0x3a9d56e753a9f8fc8a3f1f9028146a0502264f118e01], by decide +kernel⟩
def L2a_aux98 : {s : List ℕ // s.all L2a_aux95 = true} :=
  ⟨[0x3a9d56e753aa05028d40a04fc7e451f8fc2a07118e23,0x3e221107c3e1f9387e3f1f8f492431e8f42609118e45,0x3fdff027fbfe01008040200ff7fc09feff063c118f10,0x3f9fd077f3f9feff813fdfefd7ec25fafd268c118f11,0x40201008040201008040201008040201000038118fdc,0x40201008040201008040201008040201000008118fdd,0x4020100804020100804020100804020100000fee9001,0x402010080401f30e7cbe61d0783bca0f0750096e9005], by decide +kernel⟩
def L2a_aux99 := (L2a_aux96.val ++ (L2a_aux97.val ++ L2a_aux98.val))
theorem L2a_aux100 : L2a_aux99.all L2a_aux95 = true := (L2a_aux17 L2a_aux96.property (L2a_aux17 L2a_aux97.property L2a_aux98.property))

def L2a_aux101 := L2a_aux41 110 16879 0 16 0xbd05336b82eb82eb84dd84dd7f0384f17f037f037f037f0380008000800080008000800080008000800080008000800097f77b357b357b357b357b358000800080008000800080006021b34f7a017a01781b80738000800080008000800080008000800080008000800080007f0384f17f037f037f037f037f0384f17f037f037f037f03602167299855985575a592678000800080008000800080007f0384f17f037f037f037f037f0384f17f037f037f037f03602167299855985575a592677f0384f17f037f037f037f037f0384f17f037f037f037f0372dd6b9f72dd72dd9de59de572dd6b9f72dd72dd9de59de572dd6b9f72dd72dd9de59de5 6 20
def L2a_aux102 : {s : List ℕ // s.all L2a_aux101 = true} :=
  ⟨[0x1fc945f9b9dfc9460844e0844e046b1f8ba9f8baa0745a0745a04221ffbe9fce41ffbe9ffbe8283fff8001,0x1f93a5f93a605c8e0744607445fbc01fbc01fd1da0757a07579fe32204f09f7049fd3b20dcd0041fff8007,0x2012b2013a1f9ed2013a2013a20231df6815f6816097ee097edfd521f6051fd5220902a090282835ff8011,0x1f722a03b1203b12052ca052c9fb2cdffd55fdbf606c4606c4600dd1f6649f87aa025020e0e00415ff8017,0x200985ff67e00985ff67dff67dfec65fec66017b6009f6009f5fd8c600386041de021160341c040fff8027,0x1f373201d4207c2207c2207c21fc12df305600cbe0cf1e0cf1dfaaa5f2d1e01cd606d060cbe43605ff8037,0x1f92ce10565fd9f5fd9f5fd9f617dfdf22b5f22b60528e0528e09a65eb3edfdf5e10f3610f34282bff8089,0x1fedc1fc019fc01a034ea034ea02da9f65f9f65fa095d2095d1ffc2dfb5f5fb5f6070fe070fc2821ff8099,0x2027e2030b2030b2115ea04d19f97d9fd631fd6320895a0895a015adf902df902e0435604354240bff80ef,0x1f90e1fc301fc3020d8820d011fb355fbd2dfbd2e0b98e09445fb355fbd2dfbd2e0b98e094441401ff80ff,0x2026f1fb221fb222026f2026f20231df6815f6816097ee097edfc0e1fc1d1fc1d207cda07cd82834ff8111,0x20000200002000020000200001fbcd5fbcd5ffb2e057f6057f5f8085faff5fee4e04b1604b141414ff8117], by decide +kernel⟩
def L2a_aux103 : {s : List ℕ // s.all L2a_aux101 = true} :=
  ⟨[0x1eb1620760207d820d4e20d4e1e514df65960f53e1372e1372dfc865e9f1dedb960e9a60e9a43604ff8137,0x2005fdfd855fd85604d2604d260a6d5f4dbdf4dbe07d9607d95ffc2dfb5f5fb5f6070fe070fc2820ff8199,0x1fb685f91ddf91de1321e12575f9651fa515fa5160e7ba0e7b9f9651fa515fa5160e7ba0e7b82400ff81ff,0x202549ffea9ffeaa04c3a04c3a0befdfb7bdfb7be0054e0054e0000200002000020000200000083f7f8201,0x199f6e14686146861468614685def8deaa95eaa963085e3085e26b09c9b99c9b9a0f9620f960b41f7f8207,0x1fff3a0002a0002a0002a0002a0231df6815f6816097ee097edfe899f73c9f73ca0a3a20a3a028357f8211,0x1d2a421936e1936df29f21936df47520172a08b0a173ba1974e126bdd7899d04ba19a9e19a9c24157f8217,0x1f7a5a0429a0429a0429a04299fad75fad7602e8e03f3e05c3600b21f8a0a00b2201bd2038c8240f7f8227,0x1f75fe03f1603f1603f16056cdf8cadfcb06055c60304e0865e045f5f9495f9496038360383406057f8237,0x200b01fa2d9fa2da0522a0522a02da9f65f9f65fa095d2095d1fdeedfd335fd336053be053bc282b7f8289,0x1fee5a001da001da006120061200f39fcca9fccaa031f2031f200a4dfd02dfd02e0313e0313c08217f8299,0x1fd911ff0c9ff0ca063d1ff0c9ffb61fca41fd77a02f8a032420120dffb5dfee26048ee048ec040b7f82ef], by decide +kernel⟩
def L2a_aux104 : {s : List ℕ // s.all L2a_aux101 = true} :=
  ⟨[0x1fddddff595ff5960805604ba5fde35fde35fde360437e05b1dff185fcae5fcae60302e06e6c06017f82ff,0x2026f1fb221fb222026f2026f20231df6815f6816097ee097edfc0e1fc1d1fc1d207cda07cd828347f8311,0x20000200002000020000200001fc9b60080dfc9b6064d6064d5f73a5fe16dfa31608b7603e3416147f8317,0x1f4c6e0327e0327e0a046061edf4189fad720552a0b47a0b659fd795f5d6df5d6e0a2ce0665416047f8337,0x1fedc1fc019fc01a034ea034ea02da9f65f9f65fa095d2095d1ffc2dfb5f5fb5f6070fe070fc28207f8399,0x202809fe90a10e19e90ca02809fb91df57860afc5fd78dfb8b5e84660662e0272e0e6360c75c145f9b8807,0x21b155ec9e5f560df3eb5f3eb5e24c9fdc61fdc620c51210c39dc232035c1ff0c20f0ca0f0c828359b8811,0x1f2a060fb360fb35eba5e0fb35f73f9ef38a13461fb5e9fb5e9e2d15fd7a619f8e09a0602114380f9b8827,0x1e945e107ee107ee0922e0922df7e39ff3f9ff3fa1234201001f85b9f69b21c46a040c1f85b8245b9b8847,0x1ff819ff819ff81a00fd200fd200bb5fcd5dfcd5e032a6032a5fffd9fd939fd93a026ca026c8082b9b8889,0x1fec3e003f6003f6003f6003f600fa9fd151fd15201ee20369a007c1fc969fe12202eb202eb008219b8899,0x1fff6a0172201722017220172201791fd939fd93a026ca026ca00465fc60e039160139e0139c080b9b88ef], by decide +kernel⟩
def L2a_aux105 : {s : List ℕ // s.all L2a_aux101 = true} :=
  ⟨[0x1f22ae1963df3af5f3af5f3af5e4035fe075fe0760c9260c9260356ddac7e007c60f0760f07428349b8911,0x1fec3e003f6003f6003f6003f600fa9fd151fd15201ee20369a007c1fc969fe12202eb202eb008209b8999,0x201cb201cb201cb1f709201cb1fc8c5fa9ee0ffa5ffa05fda85f4d5200cc200cc203d5a03d58081f1b8a07,0x1f8739f9f81f9f81f9f81f9f81e4035fe075fe0760c9260c925fd0e1fa339fa33a08bea08be828351b8a11,0x203961fe351fe351fe351fe35202139fe2e1fe2e20137a01379ef52600d2e0633e03dc603dc4080f1b8a27,0x1df50a0689a0689a0689a0689a0478a18b41fe36a0753207531f5bbdfe91df2e162717dfbfdc265b1b8a47,0x1fec3e003f6003f6003f6003f601f79fc969fc96a02eb202eb200fa9fd151fd1520369a03698082b1b8a89,0x1fec3e003f6003f6003f6003f600bb5fcd5dfcd5e032a6032a600bb5fcd5dfcd5e032a6032a408211b8a99,0x2009ce02186021860218602186002c9fc471fc4720120205059fd071fd0720437a01e0201e00080b1b8aef,0x20821dfb905fb905fb905fd0bdf6eb1fe1b9ff9720470204701f41fa003f2003f2051820518008341b8b11,0x1fd87a007ea007ea007ea007ea01b85fc575fc57602abe02abe00fa9fd151fd1520369a0369808201b8b99,0x20537a06b3206b31fb181fb18207a9e03c4603c45fc525fc52601631fd3a1fd3a20163201630083f779601], by decide +kernel⟩
def L2a_aux106 : {s : List ℕ // s.all L2a_aux101 = true} :=
  ⟨[0x2009e20510a05109fa519fa519ffee203d8e0594dfd3c1fd3c1ff80e0e2aa0ed72067e6078dc261f779607,0x1fec3e003f6003f6003f6003f603125ff2cdff2ce05816058160c6e5fa7edfa7ee00d3600d340835779611,0x1fec3e003f6003f6003f6003f60390dffab5ffab604846048460befdfb7bdfb7be0054e0054c0815779617,0x25d3829708ab255201d4a01d4a0f2d238bb238bb1d51f1f06b99d7b65c3d65c3d5f8a1613ede640f779627,0x21da5df8c4df8c4df8c4df8c4e09bddfd42dfd42e104061040603695f7b8df7b8e0ab660ab64282b779689,0x200dba025720257202572025720c6e5fa7edfa7ee00d3600d3600fa9fd151fd1520369a036980821779699,0x2159d9fd0a9fd0a9ffe39f35fa0ea961081e1081e1404614045fd4adff235ff23602a5e02a5c540b7796ef,0x1fec3e003f6003f6003f6003f601f79fc969fc96a02eb202eb200fa9fd151fd1520369a036980834779711,0x1fec3e003f6003f6003f6003f602abdfec65fec66039f6039f60776dfc60dfc60e0139e0139c0814779717,0x1fec3e003f6003f6003f6003f601f79fc969fc96a02eb202eb200fa9fd151fd1520369a036980820779799,0x1fe892004b2004b2004b2004b1fbd3a0631206311fe789fe78a05616017be017bdf9c35f9c34083f139e01,0x1ee8321790217901f74a1f74a1f66da1205212051f91b1f91b1f681e1219612195f92f5f92f4241f139e07], by decide +kernel⟩
def L2a_aux107 : {s : List ℕ // s.all L2a_aux101 = true} :=
  ⟨[0x1ff38202aba02ab9f61a202ab9ff0cdfb27607b8e000060000601791fd939fd93a026ca026c80835139e11,0x2069620696206961dc1b2098d1e8ec5ebe361a43e06ed606ed5f6d66015c5f6e0e0e0560e0541415139e17,0x1e84622194221941f68c1f68c1f2ea6193961769df6b85f6b85f180e1757e20fb5f4d6df4d6c340f139e27,0x17908f26d1f26d1de9b15e9b15839d6cee8eb7295cc215cc2158289a725b28a1a99f1296f939d41b139e47,0x209d69fd8b9fec39fd8b9fd8ba03735ff4a5ff4a60466e059ee00fa9fd151fd1520369a03698082b139e89,0x2093a9fe279fe279fe279fe27a040f5feae5feae60502e0502e00fa9fd151fd1520369a036980821139e99,0x1fd539fecf1fecf1fcd71fcd71f55bdffffdffffe04d8e04d8e007d1fc979fc97a0368a036880834139f11,0x1e40320b3c20b3c1f325a05181e82320eba214fc206022060220d5ee01545f5a3df89c5f89c42614139f17,0x2057f602a4e02a4e02a4e02a4e16b69f3dc9f3dca06da206da202ef9f73f1f73f20a3ca0a3c82820139f99,0x1ef5f607d2e07d2de78ce07d2e11205f6506018edf4a05f42e5e7cae0ffb604bce0dd960dd94261f8ba807,0x1e95e9f8dca103d9f17620a559f2b19fa18205c89fbce1fbce1fd74e0c1360062dfc505fc50424358ba811,0x1ff7f1ff841ff84200faa00faa00bb5fcd5dfcd5e032a6032a600001fd911fd912026f2026f0082b8ba889], by decide +kernel⟩
def L2a_aux108 : {s : List ℕ // s.all L2a_aux101 = true} :=
  ⟨[0x1ef42a04c6a04c69ef42a1327a0c605ef57df33d5ffe65ffe661155dffb75fbd1e01e4e01e4c16218ba899,0x21c40dd8a2dd8a2df9f861c40ded8ddf558df558dffc6e126edc6caa1e3521e351f7ad1f7ad054348ba911,0x1fe18dfd2a6009f5ff94603ea5ffdf5fefe5fb89601dde01dddfecd601a7dfdc26013c600cbc06608ba999,0x1e558e0c91e0c91df224202741f674a066aa066a9f9b8dff911fdb7a0491204911fdb79fdb78241f0baa07,0x1fbab1fd2f9fd2f9f38920a289fa7c9fffd1fffd1ff731ff731f9fce0ba5e0ba5df6985fe22c24350baa11,0x21a931f0841f0841f4dba1f05a0931dfd875fd8a61084e1087e07081ffb51ffb220e551e4340262b0baa89,0x1e7825fd31dfd31e161be161be18be9dc0a9dc0a9fb2e214979f0711fc2f1fc2f20f94a1083064210baa99,0x21681dfbe35fbe35e04bdfaea5e647dfb8fdfd0b61ce9606bd5e98f1fdde1ff59a0a04a0a04814340bab11,0x1fc0c205dfa05df9f3529ff031f85f1fa51dfa51e0cd3208eda043e9f3a45f3a46091ca091c814200bab99,0x1fe892004b2004b2004b2004b1fbd3a0631206311fe789fe78a05616017be017bdf9c35f9c34083f03be01,0x1f9c82081ba081b9fd3b9fd3b9fcb82063ce063cdfdab9fdab9fcac60631206311fd9fdfd9fc041f03be07,0x1d731e0016600165ee9161445de855e082e6082e5ff8fdff8fe1936a01d5a01d59e507a0abc0583503be11], by decide +kernel⟩
def L2a_aux109 : {s : List ℕ // s.all L2a_aux101 = true} :=
  ⟨[0x205659fd001fd001fcb9a06e1202465fedd5fedd6014c6014c60239a01f3201f31fe669fa810046b03be89,0x1f55760221e0221e0221e0221e009d1f45f9f45fa0377a075d1fb249f73f1f73f20e2220a3c8282103be99,0x1fa935fc0edfc0edfc0ee08a05fc9b1fc9b20080a0361a0174202bca02bca02bc9fb041fb040047403bf11,0x204b15fd80dfd80e016660166601871fda1a018720010a03f61fec89fec89fec8a0137a01378046003bf99,0x225441f3df1f3df1ff8f9ff8fa103a9f8ca9f1c41f9111f911213cde0116e081d5f0f3df0f3c242bccc089,0x21f0de27f2dc23f5e766de766e165961c0e5e17dde8065e8065f1829977fa37c3a03bba03bb85434ccc111,0x21b98e015d6015d5f5e45f5e460eb5df03f5f03f5f78c5f78c6134d5fc23dfc23dfc23dfc23c246b4cc289,0x20259e03d5603d55f9135f9136055a1fe7d9fa981fda19fda19fec89f7981fb7da01d2201d2006344cc311,0x2428c5f2b0df2b0df2b0df2b0e0a5d628d3df333df333df333e1ad95d23be07dbe03afe03afc267f44d601,0x20ef4dfd025fd025fd025fd0260369a0369a061a1fbb11fbb12078c1f97f1f6ce9ffd39ffd38043544d611,0x20bae5ff635ff635ff1cdff1ce07cda03a19f5db1fc2f9fc2fa08d89f6e6204ac9fd3a9fd3a8082b44d689,0x21a249f63f9f63fa001320013208dd60ad020ad01f28fdf28fe0ddbdf2c61f2c61fe6adfe6ac143444d711], by decide +kernel⟩
def L2a_aux110 : {s : List ℕ // s.all L2a_aux101 = true} :=
  ⟨[0x2193a9f5559f5559f5559f555a057ae057ae01955f609df609df9055f9055fceae05ae605ae4143f88e801,0x202789ee989fe93201de201de200e5610dfdfa08df92cdf92cdfa729fa72a014f1fd7c1fd7c0043588e811,0x210811f75e1e8c11fdf41fdf41f11d606a161158df7305f73060b5a5f5d65f9bbdfbe95fbe94143488e911], by decide +kernel⟩
def L2a_aux111 := (((L2a_aux102.val ++ L2a_aux103.val) ++ (L2a_aux104.val ++ L2a_aux105.val)) ++ ((L2a_aux106.val ++ L2a_aux107.val) ++ (L2a_aux108.val ++ (L2a_aux109.val ++ L2a_aux110.val))))
theorem L2a_aux112 : L2a_aux111.all L2a_aux101 = true := (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux102.property L2a_aux103.property) (L2a_aux17 L2a_aux104.property L2a_aux105.property)) (L2a_aux17 (L2a_aux17 L2a_aux106.property L2a_aux107.property) (L2a_aux17 L2a_aux108.property (L2a_aux17 L2a_aux109.property L2a_aux110.property))))

def L2a_aux113 := L2a_aux41 107 6523 0 14 0xfa9d825609547d7925e49800200080020008002000800200080020008002000c485c93724dc93724dc93c561c887221c887221c88c561c887221c887221c885a7765f569dc07974db83c435cbb72edc7f71fdc7f800200080020008002000800200080020008002000826ed19724dc93724dc935a755a7d97dc076e0e5d3800200080020008002000826dc93b465c93724dc938002000800200080020007f9dfe77f9e07d7f9dfe77b5201e807a0b4807a01e7b5201e807a0b4807a01e7c2e0eb75260eb83ae0eb6da60eb83ae0eb83ae0eb7c2dd4983ae0eb83ae0eb 5 19
def L2a_aux114 : {s : List ℕ // s.all L2a_aux113 = true} :=
  ⟨[0x1f1debca4385c370b3461668bf8028804d04ec1eef93ddf27df7714565f7ddbefbb7df76567fff8001,0x1f9614069080d2101a4203663ff92800c8ffebdffbf4006e8203eff48dfe373fc797fad2021fff8007,0x200a64014c7f8310000a00013f64b802ceff771fef3c08c17e414fced202c7c020481a400435ff8011,0x1fbea3f68a818c50042a06313f68b817caff70a0075bfdcd7fa8d01931fafac0158817b00415ff8017,0x22fffbee357d562fb8d5f71abfffa80bc4fc041ffc14068a75b7b09b5e1128c229387196521bff8047,0x1fdc9bf82d7ef2f022ce0831bf6b07f9fd007a6019c401b27eebd0107a0301c075280b980451ff8057,0x1ffe4c000b800170002e0005bfff48006d00005ffe54000c806ad00e6201b1c036e806dc020fff80a7,0x1f2eebe91f7edc2fe9962ec4bcec280d75018020ba340642827ceec4160b58c27f7896ce5225ff80b1,0x1fc2b3f8567fcf50249206c03f6557fecf0132a026ac01337f5ecffeb202c0c058c80b180805ff80b7,0x1fc933e3ae7dadd09d1a15653fda57fc6afdd6a0d36c00277ca10f6c020ce0c1f0a83e142221ff80b9,0x1ffcc3ff987ff31003420068401168022cfee5a00fdc01fb8052f00a5e022ac04b480968020bff80ef,0x1ea75beba17f9ff0b6e616dcbfef6805cd0035606104116c7ca8af8556001c41b498490a3201ff80ff], by decide +kernel⟩
def L2a_aux115 : {s : List ℕ // s.all L2a_aux113 = true} :=
  ⟨[0x215fbb73a1801970674e0ce9bb7167f3c509d2218c33eeba72d730310e0621c00d98874a5474ff8111,0x1d7c3be7d983b2308456108abe8b076171047aa0916427f87c31f02d05ee39c42c1824da5214ff8117,0x1fbb2bbe6b769ff17e4e2fc9bd8be7bd4d02d620c214184275346f72d61e5dc49a58934a5210ff8157,0x1f9f73f8ce7f0e902cea0aa13f46e7ee0500c4e03904031e8028afe74601fe408098078a0444ff81b7,0x1f17c3ea3c82c5105d520baa4012f8025ef8ede0afac19977e0eefc1de0293c053d811be1200ff81ff,0x200004000080001000020000400bb8033f00135ff11bfe2383113078a60e6bc1aad8355a721f7f8207,0x1fc83bff587feb0ffd7a07f23fdf7800ab00835ffe4c01d67f015011320306c03ba80c3002157f8217,0x218ec3f6087ec10fd821fb043ff738035500025ff3d3ffa37ac9b057160a99413a382998221b7f8247,0x1e2c3c170b843ad08d8a0b85bfc3a7e5aefe069fdff429df7f644fdcfa002240065823aa24117f8257,0x2096fc144782b5f0511e0ad7bff10803c0ffef9ff4c401687fdbf0011dffc6bffcf8026e520f7f82a7,0x1fbbb3f84e80db90200a07dc3f6867ffb50154a028dc051b7f74aff50e013cc02848146808057f82b7,0x21255424aa849550a26a1d054006980e5300abdff3ec05197f6d30186600cfbfd6d80812b20b7f82ef], by decide +kernel⟩
def L2a_aux116 : {s : List ℕ // s.all L2a_aux113 = true} :=
  ⟨[0x1e7de3f35c7dfb10940231703e191833130309e0d75c25d17acfb039d60089c0fd78357a52017f82ff,0x1d812c14cf8299f0533e0a67c095a7a2c502282047140a267ee3efdb75fb11c2e5d7ecca52167f8307,0x1ffa43fd687fad100d4201a83fd2e7e7b5009860181406747da5700c0e017240c43805de02147f8317,0x1fe8f401268024d0094a00933fe837fca6ff991ff37c07c97dc0100f6201dcc03f48078802127f8347,0x1fe60c01c58025f0071600e2bfe1f7fe36ffa59ff50c07657dd8300e7601bf403898071202107f8357,0x1f8f8c00f181143022860450bff817fb37000e9ffb6c071d7fa8afed7dffc240db77fd6e04067f83a7,0x1f71f3f9a87fde903c6a078d3f52d7dc6301c520488c071f80c6d00721ff8dc0c827fe4c02047f83b7,0x1fab7bf56f8114302a66054cbfd107f82900ffe036a406d47f9a8ff74201cfc067480ce808027f83ef,0x1fed73fdae816bcff6b9fef540252804a5008ce011f4023e8070300d1601b14036d806da020f7786a7,0x1fba0bf80780f9b01f3603e6bf90f804c70125a01e4c03c97f2a300a96026c4040b8068a08057786b7,0x1f0363ded47e0a10b50216a03d60c7adb1055760abf4157e80cd701cde0d3940755811da24047787b7,0x1dc4341dea867b507a620f4c41cb7802eafb0cdf63abec7574912fd2063106bf481837ce5837db8801], by decide +kernel⟩
def L2a_aux117 : {s : List ℕ // s.all L2a_aux113 = true} :=
  ⟨[0x1f850bf0a183482fc286119dc072f7d34300065ffd5bffab7d3b8fe402090640f0a81e141217db8807,0x1f9d5bbabd88cff02ede05dbc01c8785010313a106840c90708a6ff2261a9ac465780e1e5475db8811,0x201c7bfe0d7fc32ff835ff57c01e37f7fcff96201b23fe217c85f0056a0189408c0806fa0215db8817,0x1dc27c0a0f8141f0283e0ceac02ef7ec6affd6606bf3feb48034aff615fa90c050880a102813db8847,0x1ea0ec03d380fe70228e0451c025c7f2390087a011a402347f992ff00e001ac051b80a361211db8857,0x1f66fbe4f382d2f036ee0b4bbf0767dffd03a76061b40c367e0acf9fca0204c042a8182c2207db88a7,0x1f02a4016c820a9005b2058a3fa257d7e300046011bc0ca57f192f9795ff5ac1b9f816921425db88b1,0x1fad23fa7880679018c2019e3f7af7fb16fff720365c00ef7f89cfe599fe80c02a680b1c0205db88b7,0x20ef9b827183be7077ce0ef9be36e7fb7501da20fc93fd427f2b2fe66e0201bfc418265a5221db88b9,0x2128cb6843833b3067660cecc5e877ad6af05cde014beaa15ec4d0eb3a10e34240089cf05234db8911,0x20102bf11f804cb009960306bf50c7f900ff91dffad40a767e520ff819ffe6c00e0817f80414db8917,0x1a0ecc212383b3f0848e1091c41ca7fe44fadb1f5113ea2281a1f02525fa03bf4497e8925810db8957], by decide +kernel⟩
def L2a_aux118 : {s : List ℕ // s.all L2a_aux113 = true} :=
  ⟨[0x1fc2e3f5b08069100d22040e3fbd87f4bcffb3a01e1405187f61afe64dff01c02f78089a0404db89b7,0x1fda03f9f68289cfc2ea0541403e97ddbb00aa9ff1ac061b7d4f10033a01bcc10268204c04175b8a07,0x1ddbbbd76d85ea30bd4617a8bce0e7f10d03ff1fa9f40eb27e082fbffe0c96bfe6f82fc652155b8a17,0x1f712402f48279d00bd20501402027d518ff9ddff4a4145a7f2f70167dff57412997fcee04535b8a47,0x1b67fc2de9836b30754616f4bfde480558fa94a098a412cc81dc6fe745fbb3bf7a97f2b252115b8a57,0x1fd023f710822d102a4203ce3fb3c7f67901526023e4047c7e8c2fdd5608ac400958071202075b8aa7,0x1fb94bf7bf81d1b013060260bf9437f77f00aea027fc02837f852fe6b602d0402ed80ad202055b8ab7,0x1a524c24a78494f08c6e1253c15487b938fc8fa0e7c3f8b08346af6f2df4d8c1c277d3e658165b8b07,0x1ff8a400e880920fede200744041e7f217008360125bffc67ccdf000ea01e64097a807ae02145b8b17,0x1bc97c1fcd83f9b07f360fe6c00c079190fd3aa0dda41cf87ffaefd1e5f5efc2bf97e80252125b8b47,0x1a96bc1745838ab071561d5ac40c8793e8fa37a0fea3e92081eb6f6195ff73c0fe57f43258105b8b57,0x1f9673f2ce8183d031ca06394013d7cde301315fc46c11dd7d117008be0305c13777f2fe14065b8ba7], by decide +kernel⟩
def L2a_aux119 : {s : List ℕ // s.all L2a_aux113 = true} :=
  ⟨[0x1ff3fbf7cb824470158e051bbfd3e7f78901d2e01924067e7ef18fd84a086abfd72801980207538ea7,0x20857c10af7e05afbb8df771c303f8607f0dd360fc1c0e737fa50ff4a1fe9440e387fa50523b779001,0x1e787c00a180c110488209103fb9582ddf01aba0304c1e817e47f0fcadf8e9be6d8807582231779011,0x1ecc1c0b1581355027ca04f94089480ea1023ae04864090c7eed509ee1fbb53f9057f20a2230779111,0x2000040000800010000200004009c806a5004ce00443fafa8137b01c1e02744043d80836021b779247,0x20be441be282f9106f8a0df13fd04801fafcdb60368bfd087fe2300c29f8b0404c47fe2a6211779257,0x1fffac107b7ffeb002bdfffac02c08060500a860156402ac7e08d003320056c0d6c801700212779347,0x1fef8c0e777fb2eff8b5ff16c01cb806eb0090a0126c03797e2fb00e26011f40249806ea0210779357,0x20f3c3f9e87f3d0fe7a1fcf44778d8a32b099763149c23c9816d70307df073c1d1d7bca6b20b7796ef,0x1d63bc42178480b081ee103dbfd778035eff895ff33c029f79fb11a6c1f58a3f2647ed385233539801,0x201123e93480c59018b20316402ee804750095e018b4026282faeff8cdfcd93fb077f4a60231539811,0x200823fee88024b00eb601d6c071a8126d01dc603c9409ae80363006c5ff04bfd647ff002230539911], by decide +kernel⟩
def L2a_aux120 : {s : List ℕ // s.all L2a_aux113 = true} :=
  ⟨[0x1f52fc886f8816efaf1df5e3c02637fc56ffb6601a9bff1b71a0909b72131142a9c84cc85213539a47,0x20345406e480dc901b9203813ff65800aaffe05ffcbc00a57fea3002e5ffb6bff83801221211539a57,0x1fedcc0e7b7fbeaff7d5fefac0307804a7009c20197c027b7e4ef00a16013340325804e20212539b47,0x1fedcc0e7b7fbeaff7d5fefac02538060f009c2013dc032f7e38700ce60133402718064a0210539b57,0x20c4ec2eb77cc06f980dfe2fbcbef831b700ffe01ad4035a7b0af04c1e0a43c13e2827c4281daba007,0x1db22c136380c330436e086dc033c81ef0fd82a0025bf62b806c4ff8a201b13f8c17fde22835aba011,0x1ff72c176f7ed92fe7fdfcffbeb3d809c300f1a01e8c03d17feff01676027a404ff809fe0219aba047,0x204e240a9981389029e2053c3d7298100f01eaa043fc07cb7f0090a305fbd3bf87c7ee28222daba0a1,0x1fae54334a7e9b4fda71fb4e3d6848120d01ee603ed408ac815ff005ee05ba40c67818ce2229aba0a9,0x1f162402897db3d00a260144bd579809010374602d1c03188094cf4226069741829801662225aba0b1,0x1ff023fe047fadcff811ff023f2138065f009ea0142c031b8049cfc97a0162c02d0805a00221aba0b9,0x20218c039b7eca2fee8e0107bfea081d20fd9f9fe85bfd0b77425025a208dd40c89819122834aba111], by decide +kernel⟩
def L2a_aux121 : {s : List ℕ // s.all L2a_aux113 = true} :=
  ⟨[0x1f6b9c02177ff470085e010bbf4617f33affdb20351bff7780f9afb7b6003a409897fcbe0464aba1b1,0x1fe7dbfcfb7fdb6ffb6dff6dbf38580457000b201fbc0217804f6fc7d6003e40447804ce0220aba1b9,0x1cc5dc3f3582b2b049f61f9abe818903e0f7df9efe03dfc07f1e6fd66603ffc084181082581d2ba207,0x1c9dec3d618555b09e561eb0bdef18f192f9785f311bf19980e3108129f6423ecc67f07852192ba247,0x1fe49c11217f926ff24dfe49bf2458059700ab2015bc02b7808470006e02024040f8081e022da3a4a1,0x2052ec0a7e814bb02976052ebd6cf810c3020120412c08257ef8b0a7f1fbb43f7897ef122229a3a4a9,0x1fef5bfdeb7fbd6ff7adfef5bf2458059700ab2015bc02b780596fc9160156402b78056e0225a3a4b1,0x1fef5bfdeb7fbd6ff7adfef5bf2458059700ab2015bc02b780596fc9160156402b78056e0221a3a4b9,0x1fcf13fcd07f3c4ff341fe683e53980583015c602c3c058780ee2f8dde02b8c07498078a1224a3a5b1,0x20f73be2bd8364ef8645f15ebd1b180d23019660664c05eb7c554fb539eec341d8c82d5c12358ba811,0x1dfe3c076780ecf0472603b3bd1957c1df0016211e7c008f7fd92f03bdfd79428cb8265244258ba8b1,0xb51243f9492ea90fe52581c43fc78522eea975eb3fbd67f87a5afa425d94bc16217a7cb74348ba911], by decide +kernel⟩
def L2a_aux122 : {s : List ℕ // s.all L2a_aux113 = true} :=
  ⟨[0x1f302c025b80c8b01b6e012dc03107dcd100b620142c028580118fe379fb41416cd7f55e02248ba9b1,0x1fdb3bd9e37f7d6fefadfdf5bc3a68218504a29fecfc12ab7fbacf48fa030e4063d80b72222583acb1,0x1ec674265c833b1064ce0d7ac0228874f4fb825f6b23ed647ed0f0bb65fb543f6a87ed50267923b001,0x1fb3ec43307cd26fcc5df98bc044582715023a60422411b07844303c360786c03a681a24223123b011,0x1eb1743c407eb390056a00ad4145c80f4500c1e0194408687a4b307d1602f34014b80296223023b111,0x1f94c40c72811a10234204b33fd2f81feaff2c1fe3cbfc798017104df9fd01bf9cc7f398065923b247,0x2077ec011180223004460088c0810802710046600924012480270fe892008cc012480248022923b4a9,0x216b3435407be84f6191f0793e6e98379304a460953c12a777de6fc8ee09c6c131f8263e143103b811,0x1f62dc12658020f0041e00cec09507fc690061e00a8401507e7ed03669fe7ac039c7f97c083003b911,0x1fa53bf4a7818beffabdff57c055d80abafd2f9fdafbfb5f7ee22fdc45ff334050780a0e043488e911], by decide +kernel⟩
def L2a_aux123 := (((L2a_aux114.val ++ L2a_aux115.val) ++ (L2a_aux116.val ++ L2a_aux117.val)) ++ ((L2a_aux118.val ++ L2a_aux119.val) ++ (L2a_aux120.val ++ (L2a_aux121.val ++ L2a_aux122.val))))
theorem L2a_aux124 : L2a_aux123.all L2a_aux113 = true := (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux114.property L2a_aux115.property) (L2a_aux17 L2a_aux116.property L2a_aux117.property)) (L2a_aux17 (L2a_aux17 L2a_aux118.property L2a_aux119.property) (L2a_aux17 L2a_aux120.property (L2a_aux17 L2a_aux121.property L2a_aux122.property))))

def L2a_aux125 := L2a_aux41 254 32766 0 15 0x3ed8331a6634cc69a40b481a3dd03a925324a6a3dd47ba8f724a681d4929a8f751eea3dc929925340eaa3dd47b9e0b3c16782cf05a9c93c168229045208a41147bb0f760df475587b3ef67dce0b9c137d16452c8a284889a91350df459145091645226a44d480010002000400080010001da5578e7694ed29da53b4a37d0f67faac3d9f7382e704df42848b229645226a44d480010002000400080010001da53b4aaf1ced29da53b4a37d0f67decff5587382e70600040008001000200040007694ed29da5578e7694ed2abb820bc417882f377657708001000200040008001000270231fc63f8c7f27024e04 5 19
def L2a_aux126 : {s : List ℕ // s.all L2a_aux125 = true} :=
  ⟨[0x1f1e3c043d8087b01f0603e0bf6827ed04fda0a07cb3fe3881946fb0b5f616c01bd81946063fff8001,0x1ec2bb18338a463148c6495ebf52072a94f520267a44045c72f2f06215eb9cc188588f42940fff8003,0x1ce0f3c61878c31143aa60583cd198421b084365fd9c25697485ee90bdd217c52ef9694a740bff800f,0x1c033b88778f4731e8e63d1cbb6536edcef1656602ecaec97fd50edcb1ff5440ee087bf89407ff8023,0x14135a838b9d13352602fc2f2c6b558b2b3f016dfde5b61d77bb2efbe5c82dc54129bf913443ff802f,0x1f447bef917e7ab09efe13dfbe1b67efb8ff0821b3242c6880612fb38df671c189383b761801ff806f,0x2000040000800010000200003bbe5777caeef961aa0c65777957ef2afde55fc441b8be8a3434ff8111,0x1f2f8bd6258108f074460e88beba17c537007061793c01a37f568fead1fb564071a8243c1404ff8133,0x1f7153ee2a7dc5507a060f40bf3df7e7befcf7e0efbc0fed7e7befcf7df9efc1df781fda0400ff81ff,0x200004000080001000020000402fc8056900ad1f5a2405ba7c871052f20a5e3fd4c81094040f378203,0x20000400008000100002000041cb07f6dcfedb9fc86c027981c5101bce0379c049281bfc042b378209,0x1eb133fc0085e60ff00216423e5b1828e7051ce0043c083181da300de601bcbef8d7ee6e0407378223], by decide +kernel⟩
def L2a_aux127 : {s : List ℕ // s.all L2a_aux125 = true} :=
  ⟨[0x1f90f41bc483788fc879f90f417f47e3b0fc762001e40e5e82e6cf9001f20041c0a84180082a378289,0x1f26fc012380247021260424bed557daaafb5560334c0fd57f0e8fe1d1fc3a40a628279c0434378311,0x1e83fbeed3821b705d4e0ba9be5067ca0cfecb20b974209a7bf9708b65fcffc167f81a261a04378333,0x1fd803feed7fddb0184e0309bfccd7e374fc6ea05674143a806befd915fb22c08338233e0420378399,0x1fec83fd9087b84f5321fa633fedd7fdbb07b6df7f7c00637fec2fa9fe0da5c0c5d839a2040f178603,0x1f340c15e583ea2fd5160af2bf46c834c905431f310407627f51f00fee0b69bf5af7f4ca061b178605,0x1e9373dc3a83efd024ba0fbf3face7e20503519fcd740ecc80e70ff5b214b8406187e86c0407178623,0x1f6b8c13b18276304ec609d8bf2c58320afdd5dfdf1c0a957e0d8fd3fa08a13f9d27fc800419178645,0x1fb96bf72d82d5aff94dff29beddf7dbbefb77e01dbc105f7cb38f967200f0413ce83a740434178711,0x1f1393eff285214ffd1a03033f59e7eb3cff179f8ef413687e530f9462076e4045c812240a04178733,0x1ef51c04147f5cf03c9e0793bf1ba7f99afc6ea05674143a7f496fe92e0b47bff1f811160410178755,0x1f8333e886802ed0195a0ee9409428128502509fa753f9a07da88fd49204d03f068825dc060b99880f], by decide +kernel⟩
def L2a_aux128 : {s : List ℕ // s.all L2a_aux125 = true} :=
  ⟨[0x1a34fc240f8716afff661c5abfcfc7f9f91518a11d73bc58838bacfbb628f8c0169869fe2447998823,0x1e50440b1e8130102c7a058f3ff9a837bcfd241fcb23fe1a8020cfedf9fe8e4005280a100819998845,0x1de5ac0d8b81acf0359e06b3c15d87f328fe651f1123e6da828bef0e260e7cbf9057fb760634998911,0x1f8573f0ae84ef4ff439fe87403008060100c01f5c83f0467e67cfccfa12053fff280950063f118e01,0x1cf1e39e3c9eca4f5709eae144b73896e7048f5e020ba1e17721eee43e5250c52a58688a5a0f118e03,0x1e9b1c0d0b836eb023960dbabfcd08513d05059f50b3e9ce7fee6ffdce0ddbbe3057fe92041b118e05,0x1fa573d86a830f1003f20c3c422d180d1b0bacdf78ebf3d37f166fe1ae140bbe0fb812f6040b118e0f,0x1ef023de04887ccfbd41f7a83f5c57eb8b04d7dfea8c06bd7eb8afd71609afbfd5180d7a1607118e23,0x1ecb342676811950232a04653f05b8380afff06024ac094b801cefca861126bf7757f8560819118e45,0x1ec643d8c8825b904b4209683f5ee7ebdcfd7b9fd673f90c7f7e4fefca0c1b3fda27f7f00834118f11,0x1f513bea2785722fce06113cc05b78132b1370dcefac0ebd829c9053921fc9410b27c374140f079603,0x201f5403ea807d4fb1ba01f53f26e7e4dcfc9b9f6d9414287e128fc251f84a409a88249c0434079711], by decide +kernel⟩
def L2a_aux129 : {s : List ℕ // s.all L2a_aux125 = true} :=
  ⟨[0x1f0943e1287f46101b620f2a3fbb07f760feec1ee30400728142902852050a3eddc7d5640a34019f11,0x203214064280c84f5399ea73400a880151002a1ee48408a67c004f8009f0014371a828e0063f88e801,0xe47a1c8f4391e9943b328764d4b99a973352e4da1ba36bd91477228ee451da15fd4eb2f7a3488e911], by decide +kernel⟩
def L2a_aux130 := ((L2a_aux126.val ++ L2a_aux127.val) ++ (L2a_aux128.val ++ L2a_aux129.val))
theorem L2a_aux131 : L2a_aux130.all L2a_aux125 = true := (L2a_aux17 (L2a_aux17 L2a_aux126.property L2a_aux127.property) (L2a_aux17 L2a_aux128.property L2a_aux129.property))

def L2a_aux132 := L2a_aux41 102 102 0 5 0x34e739ce84210842108421084210842108421084210841da739ce8421084210842108421084210842108c63173a10842108421084210842108c63173a1084210842108423173a31842108423173a31 1 5
def L2a_aux133 : {s : List ℕ // s.all L2a_aux132 = true} :=
  ⟨[0x94a529421084210842043fff8201,0x94a529421084210842041fff8267,0x84210842108425294a442bff8289,0x8421084a5294a10842040bff82ef,0x6c2139bdef94a108420421ff8399,0x5c634a3def949ef7ca4401ff83ff,0x94a529421084210842042b779689,0x84210842108425294a440b7796ef,0x8421084210840d294a4435779711,0x8421084210840d294a4415779777,0x94a5294210842108420421779799,0x8421084a5294a10842042133bf99], by decide +kernel⟩
def L2a_aux134 : {s : List ℕ // s.all L2a_aux132 = true} :=
  ⟨[0xabdef7d5ef7be10842142bccc289,0xabdef7c210842af7bdf42b44d689,0x93def7c21084210842043544d711], by decide +kernel⟩
def L2a_aux135 := (L2a_aux133.val ++ L2a_aux134.val)
theorem L2a_aux136 : L2a_aux135.all L2a_aux132 = true := (L2a_aux17 L2a_aux133.property L2a_aux134.property)

def L2a_aux137 := L2a_aux41 1884 1884 1 7 0x37c59714630810204081020408102040810204081020408102040810204081022ef96322b08102040810204081020408102040810204081020409123321432204081020408102040810204081020408a3186f8b2e04081020408102040810064561177cb810204081010a19122466 5 11
def L2a_aux138 : {s : List ℕ // s.all L2a_aux137 = true} :=
  ⟨[0x20540a814fb1f640f81efc5f8bf180b015f3c0580a003fff8000,0x200400801002004008010020040080100200400800000fff8001,0x24dbe17c2f85f0c287f0fe1fc3f88af09d86c2784e58087f800d,0x1f1be3826f8e30c03806f4de9c51799219e63fc83410381f801c,0x21f43e87c602c43b36ef01e03d7b7ca9c6dfb2b8eb16081f801d,0x200400801002003fd7fb00e01c037faff601c038061007ff8023,0x1fa40680d01a0340780efa5f4c197e7045f9c237e65a457f8027,0x213bdf7bf05613c1b7cafae10c217dd0020340680c10027f802b,0x1fa4067dd01a0f41f7baefdebca984708e0ec1d83a58007f802f,0x1f6bfc7ff0460d4047d2fbe0241c7eefea003fd83606801f803f,0x227c167e505a0b3fd842f721cbc47db099f6be18642651778046,0x20040080100200401802ff9ff4017ff009ffbff7fe0011978052], by decide +kernel⟩
def L2a_aux139 : {s : List ℕ // s.all L2a_aux137 = true} :=
  ⟨[0x2034367590da1b3457ff0be17c5f736e6e6fbcb90a5611178056,0x1f34107cd0960cbe482ef7a0ec327d104a01c038061001f78063,0x2123dc7b8f72123c181303e07c0f79b0560dc1b8361001978073,0x220bf37e6fce20b7e7991a20d41a74afce20c418823001178077,0x1ffbff7ff00a014007fb00201c03802ffa00c018020002f780a3,0x1fec277bf115f8c2b856efe12bef828ff20a3e47c81008f780c1,0x236b8393ae0dc1c287f0f222c3c896b4fd40c8590a56b87780cc,0x211ca167304608c6d89f035e2c0d7c5169d03fa91456507780ce,0x2004008010020031d6a70df02c37792f2557d139c65a789780d0,0x21342676909a1337a75b07e0fc1f7a6eedd042d8f028089780d1,0x1ccbbd73eef6a7c42884ef9df40090b21537c43802b6109780d2,0x24648c5d123246471912e1db7b877db0163baeb94e56381780dc], by decide +kernel⟩
def L2a_aux140 : {s : List ℕ // s.all L2a_aux137 = true} :=
  ⟨[0x21cbeb7f6fadfdc08811021fc3f883b075cfc0d81a18881780dd,0x2113e96711aa3545f72cf9e23c2f75efa2004819025a501780de,0x1ec42079912a193df7e2f4e28c457c7185f7bef7de3000f780e3,0x2123fa7a0fea0f3e57cb03e19c0f7eefddfec2184210009780f3,0x2004008010020043f87eed5e3bc789712dd7bc1782303879810c,0x21b4367950d9e51613ef8d6f9e8940290e9ee3fcd3760879810d,0x22f3e0748f81f03797ef0ce19c337dafb5f3c29852101079810e,0x1ad468709399b642669f275f3be1788ec5e5c818f63a04f98123,0x1cb43872d33a1c3e5686e5de3d956d70c5f7c8590a5644798127,0x1d73ae8ef1f5ec3bd82eeea44bd2810f260443b7c82638f181c0,0x1ee3dc8310860abf37f8f560d3f3815029f64287d80008f181c1,0x193bd28292864045d794dc228c0c7defc9f7c797902650f181c2], by decide +kernel⟩
def L2a_aux141 : {s : List ℕ // s.all L2a_aux137 = true} :=
  ⟨[0x1f23e47c9231f237d7ef0e616c397c6fe5d5c2f93e36387181cc,0x20d41a79906a0d3e3856fb5f6bfd7f2fe5fcc198061a087181cd,0x1f1c0d7af07e06bf4879002004007e6fcdf6c2385210107181ce,0x2333c4585589cd351852dbe86c0565ecbe5ac13a125a40f181e3,0x19844a89521a435077b6d762cb8d83b165edbdb7f258103382ce,0x206c0d81aefe06bea870f79ef4386db05604c09812300c398305,0x200400801002003f17e303e07c0f7e2fc607c0f81e003839830c,0x1dfbbf77f0362dc34868f99f33e677f16e06bbf81a100839830d,0x21c3e47c8f91f238585b09e13c277eafd5f7bef886101039830e,0x210c218430ce19c4588aeedddbbb825091cd48473430383183cc,0x1e3c1582b0560ac34868f99f33e680b015dbc3580a10083183cd,0x1fd4097c502604bf0811022044087df059f7c0782c00103183ce], by decide +kernel⟩
def L2a_aux142 : {s : List ℕ // s.all L2a_aux137 = true} :=
  ⟨[0x1f1be97c70de1bc9c7a0fe9e83fa846fe5c0c47b9ab6105584ce,0x215ba181b03606c2a854fe9fd3fa7f2fe5d5c3586a10081584dd,0x2133d27f905213403806ff5febfd80efbdebc2b85610101584de,0x1f741578f05619c0080100200400872f36094127d6003c518504,0x20c40c7e3031f74008010020040081f049f440f7e8000c518505,0x1fbbfd7fafea0c4017fd00600c01804f9e0440580a0004518527,0x21dc3b6d2fcdf9bbe77d10a214428aaf2e03c0780e10385185cc,0x1f7be981502a0540780f012024047e4fca0541082000085185cd,0x2034007f5002004077f700600c0180affdf9c0580a30105185ce,0x1fb3f67ecfda193e57cb08610c217d2fa612c377d2103a938880,0x2034067e9019fa421842f95f2be582b055ecbeb7d610389388d0,0x2023fc7f9011fe3fc808ff2024048010020040080008089388d1], by decide +kernel⟩
def L2a_aux143 : {s : List ℕ // s.all L2a_aux137 = true} :=
  ⟨[0x1f84207e1081f83498eb0ce31c6375aeb5cdc9798e56109388d2,0x1cd3ac8550aa1e41b836f4de9bd380700dddc8177610389189d0,0x130a617ff135ffa62a354697c358a132ec59c857f6ba089189d1,0x2003a8801162003e589efadfdbeb77aef5ffc6d80a1a509189d2,0x2004008010020040080100200400801002004008000038138adc,0x200400801002003ff80affdffbff80300600bfb8021008138add,0x1f8bf181f03e07c00801002004007e2fc607c0f81e0038118fdc,0x2004008010020040080100200400801002004008000008118fdd,0x200400801002004008010020040080100200400800000fee9001,0x200400801002003f17e303e07c0f7e2fc607c0f81e0017ee9002,0x1dfc0d81b03606c0d81aefe06c0d8690d1f33e67cc100d6e9005,0x20fbe183ef85f0c1e81cf01fc40e84309de1c11822180a6e9009], by decide +kernel⟩
def L2a_aux144 : {s : List ℕ // s.all L2a_aux137 = true} :=
  ⟨[0x209c8b826ca609b6a7e8eb212424792f25fcc29906564d8e9011,0x20ecf56a8ede47bb67aefe1cacd0626f7282b9a92c568d0e9015,0x1f4d8d7d2b3df4bea774a823a4747a70b62eba38ba58150e9016,0x2114226cd04a113c77cb09602c0586efa60bbd982e16100e901e,0x2014027f900a013fb80300600c017faff601bfd8061009869051,0x2004007a10021843d93ae0dc1b838fb1f5c9b637265a11869052,0x205c0b7bd01602bf7842fe9fd3fa7f700600bfe8080009069055,0x23b47688d11a2347d8fad8dc9b9384f09d9eb0da825811069056,0x1ffbff7ff015ffbea7d4f92403e483b0760bc1782e300ae69081,0x24cc246cf146123f87f10a2143c8829051f23e47f82a106690ce,0x2004008010020041788ebf596d3159f34df4bb97d25a108690d2,0x202bff7feffdffbfd7fb00e01c037f0ffa02404808300c289305], by decide +kernel⟩
def L2a_aux145 : {s : List ℕ // s.all L2a_aux137 = true} :=
  ⟨[0x200400801002003ff7ff015ffbff7f700600c01802100c409505,0x1ff3fe80300600bfe803005ff40180300600bfe7fc000f8a9801,0x1964dc628cb26e2898baace19c278e31c647ac7996b60d8a9811,0x1d248e91cc9a053458bee9614c2f7faf3616b978f65a0d0a9a15], by decide +kernel⟩
def L2a_aux146 := (((L2a_aux138.val ++ L2a_aux139.val) ++ (L2a_aux140.val ++ L2a_aux141.val)) ++ ((L2a_aux142.val ++ L2a_aux143.val) ++ (L2a_aux144.val ++ L2a_aux145.val)))
theorem L2a_aux147 : L2a_aux146.all L2a_aux137 = true := (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux138.property L2a_aux139.property) (L2a_aux17 L2a_aux140.property L2a_aux141.property)) (L2a_aux17 (L2a_aux17 L2a_aux142.property L2a_aux143.property) (L2a_aux17 L2a_aux144.property L2a_aux145.property)))

def L2a_aux148 := L2a_aux41 45 24877 0 5 0x3a52dd779b5b36ce6d6cdb3842108424c64a528421084135aa6af84210842108421084210841b39b66d4d6a9abe108421084210841b39b66d99cff3e66d6cdb384210841b39b66d6ce6d9b6318c62b 4 8
def L2a_aux149 : {s : List ℕ // s.all L2a_aux148 = true} :=
  ⟨[0x7e8484728477778c7a7d7c76798b8e223fff8003,0x817c827c827d7d847e7f7d827d8384021fff8007,0x847e84728477778c7a7d767c798b8e2237ff8013,0x827c827c827e7e857f807b877c82830217ff8017,0x6d6d7fb57f83837486898181728487220fff802f,0x79797f917f81817c828381817c82830207ff803f,0x7d7d837d837b7b82887d8383728485023bff80c3,0x79798b798b77778c7a7d8181728487221bff80c7,0x7d7d837d837d7d847e7f81817c82830233ff80d3,0x7d7d837d837d7d847e7f81817c82830213ff80d7,0x73738597857d7d9280838181728487220bff80ef,0x7b7b8187817f7f86808181817c82830203ff80ff], by decide +kernel⟩
def L2a_aux150 : {s : List ℕ // s.all L2a_aux148 = true} :=
  ⟨[0x7b7b8781877f7f7a8081818176887d023cff8103,0x7f7f7f857f80807b81827c827d8384021cff8107,0x79797f917f7d7d6e80837b7b788a8d2234ff8113,0x807a8086807f7f7a80817c827d83840214ff8117,0x79797f917f81817c828381817c8283020cff812f,0x686868d48c7f7f67a98b7b7b7ba5875444ff813f,0x75818781877f7f7a8081877b76887d0238ff81c3,0x7b7b8187817f7f7a808181817c82830218ff81c7,0x79857f857f7f7f7a808183777e84850230ff81d3,0x85797f857f7f7f7a808177837e84850210ff81d7,0x7a7a808c80808081818281817c82830208ff81ef,0x7a7a808c8081817c828380808181820200ff81ff], by decide +kernel⟩
def L2a_aux151 : {s : List ℕ // s.all L2a_aux148 = true} :=
  ⟨[0x6a9d8b798b7c8b8e7c828b7f708282261f7f8207,0x7c88827c827e84857f8081817c828302177f8217,0x769a8876887a8c8f7d808181728487221b7f82c7,0x7c88827c827e84857f8081817c828302137f82d7,0x639f8d7b8d83837486898b73649a79221c7f8307,0x80807a868080807b87827b877c828302147f8317,0x83837d837d81817c828377837e848502187f83c7,0x79857f857f81817c828381817c828302107f83d7,0x7d7d897d837f7f8680817f7f868081020f7f862f,0x7d7d897d837f7f8680817f7f86808102077f863f,0x79799d798b7d7d9280837b7b907e81220b7f86ef,0x7d7d897d837f7f8680817f7f86808102037f86ff], by decide +kernel⟩
def L2a_aux152 : {s : List ℕ // s.all L2a_aux148 = true} :=
  ⟨[0x7a7a808c8081817c82838080878182020c7f872f,0x7b7b81878181817c82837f7f86808102047f873f,0x7a7a808c8081817c8283808087818202087f87ef,0x817b8181817a7a7d7d80767c798b8e22379f8813,0x827c827c828080818182798b7a868102179f8817,0x7d7d8383837d7d8a847f81817c828302079f883f,0x83837d837d7f7f7a8081797980868702339f88d3,0x7d7d837d837f7f7a80817f7f7a8c8102139f88d7,0x7b818181817a7a7d7d807c76798b8e22349f8913,0x817b8181817e7e7f7f807c827d838402149f8917,0x7a7a808c8081817c8283808081818202049f893f,0x817b8181817e7e7f7f807c827d838402309f89d3], by decide +kernel⟩
def L2a_aux153 : {s : List ℕ // s.all L2a_aux148 = true} :=
  ⟨[0x7c7c8282827e7e7f7f8081817c828302109f89d7,0x7e968472847a8c8f7d80798576888b22171f8a17,0x7c88827c827e84857f8081817c828302131f8ad7,0x8b737373976e8086987a69a563998d52141f8b17,0x7b87817b817e7e858580828277838402101f8bd7,0x7d7d897d837f7f8680817f7f86808102071f8e3f,0x616185618562628cb06e9f9f39a5ab523bf790c3,0x79798b798b7d7d6e80837b7b6ca281221bf790c7,0x7d7d837d837f7f7a80817f7f7a8c810233f790d3,0x7f7f857f85798580867b83837284850213f790d7,0x7373859d857e7e93878486866b8386220bf790ef,0x7f7f857f857f7f7a80817d7d788a7f0238f791c3], by decide +kernel⟩
def L2a_aux154 : {s : List ℕ // s.all L2a_aux148 = true} :=
  ⟨[0x7a8080868080807b818281817c82830218f791c7,0x7b7b8187817f7f7a808181817c82830230f791d3,0x7c827c88827e8479858081817c82830210f791d7,0x6a6a7cac7c83837a8989848475848a2448f791ef,0x7c88827c827e84857f8081817c8283021b7792c7,0x7c88827c827e84857f8081817c828302137792d7,0x7d89837d8381817c82837d7d788a7f02187793c7,0x79857f857f81817c828381817c828302107793d7,0x7d7dc57da17676a07c826f6f99757b520b7796ef,0x7d7d837d837b7b82887d838372848502339798d3,0x7d7d837d837f7f7a80817f7f7a8c8102139798d7,0x80808080807e7e7f7f807d7d7e848502309799d3], by decide +kernel⟩
def L2a_aux155 : {s : List ℕ // s.all L2a_aux148 = true} :=
  ⟨[0x7b7b8187817f7f7a808181817c828302109799d7,0x7c88827c827e84857f8081817c82830213179ad7,0x77897d7d837f7f808c8185857486810210179bd7,0x73a35555797498567a807b4b7b9fa5523deba003,0x7b818181877e84797f808288777d7e021deba007,0x7a8c7a7a8c7c8b6d7f7f81906c7e84282deba00b,0x7e967272847a8c6b7d80798576888b2235eba013,0x7e967272847a8c6b7d80798576888b2215eba017,0x83837d7d7d7c827d8384827c7d83840225eba01b,0x7c887c7c827e84797f8081817c82830239eba0c3,0x7c887c7c827e84797f8081817c82830219eba0c7,0x7b87817b817f7f7a808181817c82830229eba0cb], by decide +kernel⟩
def L2a_aux156 : {s : List ℕ // s.all L2a_aux148 = true} :=
  ⟨[0x7c887c7c827e84797f8081817c82830231eba0d3,0x7c887c7c827e84797f8081817c82830211eba0d7,0x7b87817b817f7f7a808181817c82830221eba0db,0x4c7c7c7ca07b7b5d81819b8f4d717d563ceba103,0x86807a7a8080807b818275817c8283021ceba107,0x7e7e7e7e847e7e797f807f7f7a8081022ceba10b,0x84787e7e847f7f7a80817884797f800234eba113,0x926e6e6e927593577b815b8561858b5614eba117,0x857b7b778781817383837c7e7480841624eba11b,0x7474747498797f5b7f857593577b815638eba1c3,0x74747474987593577b81797f5b7f855618eba1c7,0x837d7d7d837f7f7a80817f7f7a80810228eba1cb], by decide +kernel⟩
def L2a_aux157 : {s : List ℕ // s.all L2a_aux148 = true} :=
  ⟨[0x7e7e7e7e847e84797f807f7f7a80810230eba1d3,0x7d7d7d7d837f7f7a80817f7f7a80810210eba1d7,0x7b817b7b878282727e807f7f7581831220eba1db,0x7bb76f6f8180927183867694738588221d6ba207,0x7bb76f6f818092718386769473858822156ba217,0x7b937b7b8180867b818280867b818202196ba2c7,0x7b937b7b8180867b818280867b818202116ba2d7,0x86aa6262868d876387934f9d618585581c6ba307,0x3bb97171958b85678b919c904e727858146ba317,0x7c887c7c8281817c82837e84797f8002186ba3c7,0x85857f797f7d7d787e8b7979808687022d6ba40b,0x85857f797f81817c828381817c828302256ba41b], by decide +kernel⟩
def L2a_aux158 : {s : List ℕ // s.all L2a_aux148 = true} :=
  ⟨[0x85857f797f81817c828381817c828302296ba4cb,0x81817b817b77837e848583777e848502216ba4db,0x877b817b8181817c82837f7f7a8081022c6ba50b,0x877b817b8181817c82837f7f7a808102246ba51b,0x877b817b8181817c82837f7f7a808102286ba5cb,0x86807a7a808282777d7e737f80868702358ba813,0x9d7643769a499a9182827c765276b558258ba81b,0x7c887c7c827e84797f8081817c828302318ba8d3,0x86807a7a807f7f7a808176827d838402348ba913,0x587c46468e6d7f31799d7f49559d9db6248ba91b,0x7e827c7c827c807b818281817a808102308ba9d3,0x8b797f737f7a8676888a837779858112250bac1b], by decide +kernel⟩
def L2a_aux159 : {s : List ℕ // s.all L2a_aux148 = true} :=
  ⟨[0x7c887c7c827e84797f8081817c82830239e3b0c3,0x7c887c7c827e84797f8081817c82830219e3b0c7,0x7c7c827c947d7d847e7f82826b83840229e3b0cb,0x7c887c7c827e84797f8081817c82830231e3b0d3,0x74747474987593577b81797f5b7f855638e3b1c3,0x7d7d7d7d837f7f7a80817f7f7a80810218e3b1c7,0x7d7d7d7d837f7f7a80817f7f7a80810228e3b1cb,0x7e7e7e7e847e84797f807f7f7a80810230e3b1d3,0x7b937b7b8180867b818280867b8182021963b2c7,0x85857f797f81817c828381817c8283022963b4cb,0x7c887c7c827e84797f8081817c8283023183b8d3,0x7c827c7c827a807b8182857f7a8081023083b9d3], by decide +kernel⟩
def L2a_aux160 : {s : List ℕ // s.all L2a_aux148 = true} :=
  ⟨[0x7d7d7d7d837f7f7a80817f7f7a8081023ce9e103,0x7a7a8080867f7f7a80818282777d7e0234e9e113,0x7d7d7d7d837f7f7a80817f7f7a80810238e9e1c3,0x7d7d7d7d837f7f7a80817f7f7a80810230e9e1d3,0x7d7d7d7d837c7c7d83848282777d7e023489e913,0x7d7d7d7d837f7f7a80817f7f7a80810238e1f1c3], by decide +kernel⟩
def L2a_aux161 := (((L2a_aux149.val ++ (L2a_aux150.val ++ L2a_aux151.val)) ++ (L2a_aux152.val ++ (L2a_aux153.val ++ L2a_aux154.val))) ++ ((L2a_aux155.val ++ (L2a_aux156.val ++ L2a_aux157.val)) ++ (L2a_aux158.val ++ (L2a_aux159.val ++ L2a_aux160.val))))
theorem L2a_aux162 : L2a_aux161.all L2a_aux148 = true := (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux149.property (L2a_aux17 L2a_aux150.property L2a_aux151.property)) (L2a_aux17 L2a_aux152.property (L2a_aux17 L2a_aux153.property L2a_aux154.property))) (L2a_aux17 (L2a_aux17 L2a_aux155.property (L2a_aux17 L2a_aux156.property L2a_aux157.property)) (L2a_aux17 L2a_aux158.property (L2a_aux17 L2a_aux159.property L2a_aux160.property))))

def L2a_aux163 := L2a_aux41 126 32382 0 22 0xb0f301093c480c10a03042859df21677c8b3aaa2ceaa6f2769bc9da859df21677c92d6b978606864b21fe4128769420732292d6b9786067f904a192c88769420732280000200000800002000008000020000097a6bdf0acb7c2b2df0acb7c2b2ddeb25424f12c3cc080c10a03042859df21677c5e181a4b5ae864b21fe412876942073225e181a4b5ae7f904a192c8876942073228000020000080000200000800002000007c2b2e5e9af7c2b2df0acb7c2b2ddeb25691729a45caa70b3a4ecd070998209e6e691729a45ca95ef8257be07f78fa09e6e888c362230d7097d5c25f589aa56103677a226de889b9098f62d6fd7a226dd68f5691729a45ca93b3429c2ce70998209e6e888c362230d7097d5c25f589aa56103677a226de889b8b5bf64263d7a226dd68f572a5c9ca9724e88e93a23ad7da5a9721280000200000800002000008000020000077a5e9de97a77a889dea22a9ba99dea22 5 25
def L2a_aux164 : {s : List ℕ // s.all L2a_aux163 = true} :=
  ⟨[0x7daf0c3fc46f9fe237d03756583d577bf5cf09f57c7cfd63a28a4a94be185cdfd8450fec2287f61143fb08a20c6a70243fff8001,0x825d773ee77da062be4fb9df682aa9f3dc00660c1c7b060e3d811e8cc0e98ede9d0e30a3c61816232be787f61e98b6161fff8007,0x7ddeadc0e7436126ffafbbd5b7ff972c28299de91046fa23138b126a402e56216d4e0f1cc4078e620421eb0e2d6c1a242bff8009,0x756413c7164f60be292eac827918b90ba47d321b32350d991a84d61f4198451d6b956f116c783bf5dbe47d0663af96540bff800f,0x810799be1a585eecf5f034e1183c1cdbdc38f5f5d9faf9eb4b8b775f4187201fced24fd37b47e9bda3ee1b961cb6da2421ff8019,0x760e77bd5200e375e7f09b7f7868b74bc6c521ed9dcd05e39e8b33dac260cddffbcd2ffde697fef34be43ff20eecc02407ff8027,0x7e03a73f64062065b7502e6328226b03ef35bdfc3f8901815f8351bfc088201fcfb6affa6747fb907c0a323607dd700603ff802f,0x7e0f073f5bc59fade2d05f2668379a93edfb25fe8edaff476d83e59440aa1b1f84cd2fe9fcd7f4fe6c1c8e2206a0180401ff807f,0x8dd2793975bd9cbaded1ba4f291316b45dd1ddc51406e28a039a1b8cc4181ddfa1c66fd0e337e8719bd3faf62d90ee542aff8089,0x7fa01e3fd00f1fe8078ff403c81df6a40368edec0c42f6062186334ec3ffe560e111f03c15381e0a9c08b5be2c5bd2340aff808f,0x7b1bb73e1363e15a8350d9dab8719863cff599ec8a27016cad8c293d4203569f475b6fc82887e4144407cafa1c959e2402ff80af,0x7fdf5abb0eb1607e87f03f43f8414e4bdc0715eaa99cf554ce8f15acc25eff202500701280374b744bfddcd22744742420ff8199], by decide +kernel⟩
def L2a_aux165 : {s : List ℕ // s.all L2a_aux163 = true} :=
  ⟨[0x7e00253f4a8a1fa545106d58e836ac73ef85edfd0412fe82098416ed40c2c79f7c2f6fe82097f4104c20b76a06163c0400ff81ff,0x7e028b413137a0989bcfd1b4780a868bf85721fc57acfffaa2858f75bea3c35faf248fd79247ebc923f5e492194498243f3f8201,0x7f1272c02de1a016f0d006ffe80eb963f6718207bfed00606780ad3ebfcb199f98a0d05479780e4043f3141a05429e041f3f8207,0x827a8cbe86dcdf436e704f51983e1bac1195a9f4a7dcfa53ee85f0d240a9771fa04b301b6ff80db7fbef873e0f9816142b3f8209,0xa0cb2236ae981b574c1419644b1a14a4a44c9da5d07eb04157d2c663c6c5425cfd0b2fed0c97f6864b50a9b68ef5bf740b3f820f,0x7fe211bff108dff8846ffc4238095a8bf4d485fc52f6fe297b83782b40949ca007024fd25927e92c93fe9f360b39d604213f8219,0x6d65694130f2a49bdccff432690c243386b6e6007cab0efcfd92e48ec1e807df435eafa1af5846ccebfe2a861295c654073f8227,0x7ad3013ed141a1b2c25010cd28587273d7816dfa790f04ac438721fec104a0df884befe2b1380fd15bf385f614e90e14033f822f,0x7d097a3fde8c1fef46107fd8082741c3f36099fbdc20fdee108338e5c100725f9b04cfdee107ef708419c72e08039204013f827f,0x7df5a8c19e7960cf3cafbeb517fa521c24090decd81af66c0d8936e7410a35a11e094f2a66e79533741cfdee2fb9e2242a3f8289,0x825a253ea2fc9f517e504b44a8379cb412d1a5f3099af984cd874268c0a3a1dfe1d9b00f781807bc0bff53f60e2286140a3f828f,0x7bb395bdf90be1d9ed308bd1587b164bc76031f478d90564068bef1bc1344fdf51d6effac557eb5e2bf9aeca14825024023f82af], by decide +kernel⟩
def L2a_aux166 : {s : List ℕ // s.all L2a_aux163 = true} :=
  ⟨[0x7edababf6d5d5fb6aeb03e17f82a456c04a30df7e226fbf11382a37f4021559fca63d00dd98806ecc3f70b6607b77604203f8399,0x7ad847c1e9f5e0f4faf07a7d785eeb0bd5020a180a390c051c795c8dbf621c6050dc2fe5f4f889697b944d3a14f408281f578407,0x88eea434ee46a43aac8ffa6ca929a2b45b3591ebee75174f3c6e559cc12f72dd8e5591b16648686c238728edf9235a282b578409,0x7905463d6f8ca0e31f8ffdfc488af5f3fc4b8a0132e5012cd2768882c14b6edf142b8f8a15c8d3da43deceae07d9f22435578411,0x7e0a5bbc7b1661c17feff6b1b8453debf86cc9fd418903a7dc79158cc18e2edeebc330222f585ab84bd6b52a1c390c2415578417,0x82f4c8bfdc65e53b042cbf57d98422fcab0ea1e4dc552dd0c85c44613de5de9c8c292f011819a5dafbdee8f61e0c325a21578419,0x7c96e63e27492342730f56ca0830bda4152cadf5d4cb06c3fb7e7a52c116fe5ed45bafdc10b85c152c06cd3e0e653e1607578427,0x7cadf7bbbf9a6334b22ff12ab854d07bdee961fdad950764a67fd1e54283fb1ece072fea53182bf2ebfdc8c6163ace1405578437,0x80816ac11a6560d0eeb0102d581a110beca47a0da105034d8a7ec5c6415abb1ebf01300ae7d81d08abfff3de0b7cee1419578447,0x7d55a5c2594f61e8feef9d4b37f051ebee1eb217ea1506e8e87c08a9c3a037dca2d9306da3b83bfd9bef95d21ce4642411578457,0x85f4e7c0a5515f49446f9738b7f70cfc484f15f30766fabc3d7cc4b1429659a0c8290e69e9e8bdd4e41241e6206cce282a578489,0x7cfb5bc03ee1e01f70f00fb87810d96bf579e9fec7f6ff63fb7d47f14107315fc1b6cf844c884ab2d3f5f5c60536680434578511], by decide +kernel⟩
def L2a_aux167 : {s : List ℕ // s.all L2a_aux163 = true} :=
  ⟨[0x7fc0263d1142216f4f8ff804c80dfcc3f3a4fdf9254efc92a77de45ac1810ede99a9b0070e5803872bfe9bce13c4f21414578517,0x7a01763bca38239fbd8ff325480b8d040433be016caf00b6577ff632c323c0df4c6cafc9b2d83e54abef44ee10e7b21404578537,0x8359d53c0f48a3d50150a73568599213bfbe7649e862f3021976d744c1015add0157b0311998188ccbf6f8262829d63410578557,0x842c763f50e51fd5584feaac27fe534405ccda028fd50147ea7e89adc1b91edfcf518f7b1b4840df73f7a91e0aa5fe0420578599,0x7ee8633f7431a1395ecfd41b68008093eb79760c35db061aed7b3033bfb80d5f5ec530788b983c45cbdf38ce15e462141f178607,0x8140b63ca153a051e510239e481d089413a39e004f630027b17cb9e14102481faca2b07d7218456dcbeccf5a0251e8042b178609,0x847999beecd363ae862e3b0597f40d4bdc02f1f6623513340e760e0641284a1cf2522fe23d97f11ecc1119be2061561435178611,0x7da1ef3d83f1a1a73f4feac8a81bf8b3e7858e013946fd3f377c606cc1ac35de4c27f01b943816bb1c0174d611c0ae1415178617,0x83ed573c9023a0494d1003b9a81317c403425204d91d0225067d7103c172885f6c9f106ad9c8356ce3ecd32e014c1a0421178619,0x7d65eabb6055e44fc32fa6c7d89f2e1baed499ed5a1d0bf0ca881c1fc3064bde9918aff0bb185aefdbc98bea1ebdc82407178627,0x7a872940d1baa148f1cf50e5289a3493d45d8dee002f0d29bf83ae13c00b865fde06ef6bbc786d92fc1c5f5e016d721445178637,0x835d2fc395c321cae18fb892c7fdf5b3f4771e11544d028f1a7db67c4289c45d4c30507e52980e50ebea9fee12c4282619178647], by decide +kernel⟩
def L2a_aux168 : {s : List ℕ // s.all L2a_aux163 = true} :=
  ⟨[0x7c1ff041837520de408f984948475d43ed5f460aae1301f99d7e7077c28b6d5e7dd9f04c55381f091bfeb29615a10e1411178657,0x81af73bcc6d060ced3f03175f823f46c164845fff4870089537bc5cc412c929f84bf105d7d483b74e3ea0f25ffd3ae042a178689,0x8139e1be856de12f126fd6fbf7f6b76bfabcb9ff4710ffa3887ca787c0f1b95eb938b011269808934c0208920cf9b80434178711,0x7cbbe03a0f8e234bb18fdf34c8373e23c8b37df966e6fcb37379a26dc3852d5c6d0c3051ed5828f6abfc1ff62409163414178717,0x8002e93cc781a0c63b905ea5483cc854271ae1fb6048fdf7ac7aa0bcc09a0adf487610866b684dafb3e6cdadff51120420178799,0x7fdef4bdd7f760e44bf001d8f80c25ec0a02560133230099917c15734068339f5e5b1048cc6831dbe3f3792e05a6d2043f138e01,0x783a6f3ef71722dc01504122a8423da3f7927a13189d098c4e7993b4bf7dafdefbb950186ae8b96bb3ac872618dcfe241f138e07,0x820c19bcde04608b10702c8f382bc14c15f22dffc97b007b057c783f40fe301f7bd5d06910a8393a93eb9eedff451a042b138e09,0x7eba63c0cb36613028af872dd827bb0be8db12037bad0cdb2c7ca795c041715f82f6b01099b8343ccbe11d8a072330040b138e0f,0x839601bc6ae8a051828f4945c80fe823cf0d560459810e2e3a7d511cc1a74fdf6c63506abbe8355df3eb4b56021ef60421138e19,0x7b8f774144d320f23a8fb4a0a84e97d3f600f5f5097707f02181843b3fe08d1fe482afb09dd835593c070df1fc7eac0447138e27,0x8078df41460aa0a3054f88eea7daea33d835e608a58f05ffcd80738fc22ac4ded99d701b4cd8317f3c045ce612d47a1419138e47], by decide +kernel⟩
def L2a_aux169 : {s : List ℕ // s.all L2a_aux163 = true} :=
  ⟨[0x81fb4f3d3138a07ed3d03af16828b2241ce721fe0f28ff07947cb9a5c0de04df6de0d06b7aa835bd53ec99260118ae042a138e89,0x83fd963c84f0229c7dd02160e8325cc413a4960a1aaaffdc917702a24212c81f0fce308a4ef84ab72bdb368a17c574240a138e8f,0x83e842bc93bd602725300f1a181620dc0342be02fb0301c5097df49c4184711f6de0d06db6e835bd53eb7b060160360420138f99,0x83b1eabfb003dfd801efb6d8f8441bdc1d1cddfef612ff7b097bcee34054c8209488cfedb587f6dac3dbf85604055e061f479407,0x84073742039ba27aad0b84c5c87f5fc4fb6559f4085905cb265c6242c2ef05de5d3dd3670ac9b38563d4c41622b232642b479409,0x809023bdf0405ef8202feb71387c32ec0e0a22033709019b847d060ebf7f2c6166f07061c11830e08bc518e9fd77340a35479411,0x7ded44bdf9ba9efcdd4fcf35488a5dbbeda089fd2b1efe958f7efd61c0654d6133eeb0407a78203d3bbc6d4e11337e0a15479417,0x81c4743fb7949eb22ccfbddf887bfb24176631fbf494fc4b947d7ce8bfd3fb619207cff5a3a837c383ccc685fe7b620a21479419,0x860d3c3f493b1fa49d8fd24ec7fa8ec410c2ee059c6b02ce357aa14a418b689fcf42f019cdd80ce6ec07e60a00edfc082a479489,0x8830063f11a21f88d10fc46887f42ea3f98e7dfc1a0efe0d077a326ac1dfa6e050dc2f6f5057b7a82c05995e1743ba1434479511,0x81af453e08d19f0468d035e8a82ceeb3f3a4fdf9254efc92a77de45ac1810ee104906fc92a77e4953bef22d60c08761414479517,0x8f2c3d3f5a629fad314f26dca82639d43250ddf846f6fc237b75a312c589a8e069ad6f8e36f7c71b7bf439f61f5c661820479599], by decide +kernel⟩
def L2a_aux170 : {s : List ℕ // s.all L2a_aux163 = true} :=
  ⟨[0x9074f541c4e7a0e273cc6fc7a93d3e73efcc4607a4eb3a7aed6edb64ba9063e28d422fda0e57ed072b5e14e6365c0e5a1f079607,0x83437e3f3fe71f6a1ccfcc0f083d35140e9c11ff7bd8fe0f367ad045c2071560a1a390124048092023e51b06053572062b079609,0x842cc5bffedfdfc9992f19379823a96c0147e5fbbf32fcbff38054ea40a6fda0841590006747f2bdf3f71de602c3d60835079611,0x85a8243d692b1eb4959035a2e87ef593bc6eee0afd77057ebb7ad3ea41a982209f10f03b881806f27bc41da20b96540455079617,0x89abc6c20665e0cd8cf010489833633c693401f01770f65e886e8943c1b852603b756f2c1717960b8c00ab7223c2342621079619,0x83ee99c01f01600f80aeed2db83edf1bfde5ee06a9bb0354dd793bc3bfa437e290d6100425c80212e3cb21c9fb7df4142a079689,0x813dedbe9af55f4d7aafe380782e506be8589e02f9c3017ce17bd2b5410137a050904feb8507f5c283fc779e04694e0474079711,0x8ebeeab90dafdc091ff08e12986200dbf1e5fa0b672b05bd8e7633ca4557efa2a82370985d382d1063ac086dfb09f02420079799,0x8aa0d2bf4464dfa2326dae6028039c7436ae4a0ad88d056c466af3c8c0fa2fe03ca9af680b77b405bc353aae03ca9a247f03be01,0x7d4c8e42c300a161804f418a0804e923edfa7a0bdd0505ee827ebfebbfe97a5fb570d05329882994c3e1c3ce03a5a2081f03be07,0x8438563fc18c9ff66d8f199a68012ec414080a01cf9500e7ca79e2e5c070446005be4fc61c07e30e0412a7e6046d46062b03be09,0x7bfe5d3fb6e79fdb73cfec8ba8653d94240c89f9b1c8fcd8e47784d5bf6c8ae08ced9009b3a804d9d3f0dc15f22cea0a2103be19], by decide +kernel⟩
def L2a_aux171 : {s : List ℕ // s.all L2a_aux163 = true} :=
  ⟨[0x86ff673e2fc81eedfc0f8ac3c842b6841ec9a603992b01e97b7ad1a7411c5e20a27bb0147ab7ffc35bf09229f0e74c046a03be89,0x86701c3d54eb1eaa758f553ac8d709c45f52be06700703380369d9a742b3fea0577f30955b384aad9bd45511e58ec8246003bf99,0x8715f93eeb019f7580cfd6caa80b1a9415357dfa3ab2fd1d597d975c404e6721ce5aefd73d37eb9e9be7ef91fef1e0066accc089,0x87e1cfbfb8cb5fdc65af3872b8005d7c0baf89faa828fd54147f2a61bff43761b3a5afe4cdf7f266fbe0b5f20472a4046a0cc289,0x8d02263a4e341ee03c8f992a8894dd8431f40dfd30fefe987f833557ba5f28631919b0d36f17fb6eeb5055f61026d6163f44d401,0x9c714b3cd4039dfe544e4a08a7ed4c944fee5e1852cf039b8b77c2e5bf4cf86129886fe1ca77c761bbffb1fe129c921a2b44d409,0x849c5dbdd6d29ef6f0efdd3dd852c30c24d48a0485c10242e07a321abded3c60d5dc900e5f68044dcbdf4562001118063544d411,0x9779e23f03fa9e95616e30c58844cf24918cd9dac1bf0237a573ca7e408de963b3744f946cd7e8ca5bcdeba9f6e022266a44d489,0x8313733f06891f83448fbc3a27fdd254100f25fa230efd11877db4e9404b72a0a831afd11877e88c3beda74a025b94043444d511], by decide +kernel⟩
def L2a_aux172 := (((L2a_aux164.val ++ L2a_aux165.val) ++ (L2a_aux166.val ++ L2a_aux167.val)) ++ ((L2a_aux168.val ++ L2a_aux169.val) ++ (L2a_aux170.val ++ L2a_aux171.val)))
theorem L2a_aux173 : L2a_aux172.all L2a_aux163 = true := (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux164.property L2a_aux165.property) (L2a_aux17 L2a_aux166.property L2a_aux167.property)) (L2a_aux17 (L2a_aux17 L2a_aux168.property L2a_aux169.property) (L2a_aux17 L2a_aux170.property L2a_aux171.property)))

def L2a_aux174 := L2a_aux41 7100 7100 0 4 0xe88558888888888888b28b88b828b8c6666c8e58852bb8888888886c66c68b828b85e88566cc6688888888b82b588e58888bb28888885885e888888885588e 6 10
def L2a_aux175 : {s : List ℕ // s.all L2a_aux174 = true} :=
  ⟨[0x802008020080200802008020080200802008000a3fff8000,0x7f9fe7fa0181e0080200802007fdff7fdff8140a013f8007,0x7d5f57d5f58ddf97e5f97e623802008020080078001f800f,0x7f5fd7f5fd83dff815ff7fdff7f9fe7f9fe8281a10af8015,0x7f9fe7fa0181e0080200802007fdff7fdff81408402f8017,0x7d5f57d5f58ddf97e5f97e623802008020080076000f801f,0x7d1fa7ea0f83df780200826037f5fd7f60983c3601b78025,0x7c5f77c60f89e0280a0280a027edfb7edfb8645600a78035,0x7adeb71e219a5fb7ee197edfb7a9ea821ea9411a00278037,0x7f1fc7f20e839fc80a0280a027da0280a0280828017b8043,0x7e9fa7ea03855fe7f9fe7fa0a7fe057fdff7fc2a005b804b,0x7d5cb75e378f5ef7be0781e0d7520481204870baa00b805a], by decide +kernel⟩
def L2a_aux176 : {s : List ℕ // s.all L2a_aux174 = true} :=
  ⟨[0x7f5fd7f603825ff7fe057fdff7f9fe7f9fe8281a10a58095,0x7fded7fe058460780601805fd7fa00802008302a022580b3,0x7edfb7ee0a82a0080200802007f1fc7f2088202a00a580b5,0x7d5f57d607896057cdf9816057b9f47ea1284858245a810a,0x7fdf380a02845f77ea0680e037e20180604804244452812a,0x811e379a13872007de00802097c2088220882058205a814a,0x93d656864f985ef7bdef7ee4985a64a80ba85a96a003825a,0x802008020080200802008020080200802008000a32218290,0x7f9fe7fa048120080200802007f20280a028080a12218291,0x7ddf782609825ff7fdff82dff7e1f87fa0a8282a022182b3,0x7f9fe7fa048120080200802007f20280a028080a202182d2,0x8020080200802017fdfd8060180dfb7e60380c162c128308], by decide +kernel⟩
def L2a_aux177 : {s : List ℕ // s.all L2a_aux174 = true} :=
  ⟨[0x7a5e37a60d9560b7e5f37fe05711f47d2248a8b82412830a,0x821f07b60b822017ee01806017f606825fd7f4282012834a,0x8360d8360d6fdf47d1f47d21282e0b82e0b82c5479598440,0x8220280a04802057fdf97ee01826077f5fd7e41a285184c8,0x8160581605815fe799fe812107f603825fd7f42a205184ca,0x841f87e2107e20c7d1f48320080a0280a027f02828588548,0x811fa7f206801ff7fdfd815ff80601806037f4082058854a,0x881f07c2207c2177b5ed8160585dff7fe057cc58285085c8,0x802008020080200802008020080200802008000a1348a401], by decide +kernel⟩
def L2a_aux178 := (L2a_aux175.val ++ (L2a_aux176.val ++ L2a_aux177.val))
theorem L2a_aux179 : L2a_aux178.all L2a_aux174 = true := (L2a_aux17 L2a_aux175.property (L2a_aux17 L2a_aux176.property L2a_aux177.property))

def L2a_aux180 := L2a_aux41 107 24683 0 17 0x307e8ce4467223649206610330824040512028901447ded3ef6a0901014480a240511f7b4fbda80004000200010000800040002000100008000400020001000080004000200010000800040001c3d13aa484bc37f023b40dc9c80004000200010000800040002000100008000400020001000080004000200010000800040001fde316857f78bfbc5f302f32770f4425e27548dfc06e4e4768200010000800040002000100007f78bfbc62d0afef17993be6060001000080004000200010000742c3bea1df51218885b442da1fe70f9fe7d02434c1fc6101667f9c3e811f3fd0d3080b33f8c1fa091d686f643e6622060fd0472a0418d20c68f464867d433e9fa08dec88eb43e661fa091030 4 19
def L2a_aux181 : {s : List ℕ // s.all L2a_aux180 = true} :=
  ⟨[0xfba15f742c01238298f085ee041dc083b8029af8526009ac03348066900cd2019a3effc167fff8001,0x62f12868f50d1eace3d59c7937beefdd57422eea07da42dea4e762f7ad6d9d8155c89e3581fff8007,0xf61aa074440e887ff34ff191fcd23f9a47dd3700bce017b40e1e7b000f855609cdc16d40435ff8011,0xf258e0c1dbf1d7812d704c05fe47bffc57d36706cfe086bbf8bc80ed0fb1f2084140a221415ff8017,0xfbe720afa3ef9c81b3903672015cc09017e5df0a59e06b5bd5ef86056fa296018ac0fc9141bff8047,0xf7e8207d6402bc81b39082f1ee7cc0cc97f9ff0cdde0bbdbdbdb858c6f2dd5ffa6c22691411ff8057,0xf5c85f0c4be1899164efe476063040c6c82c8d085ea0b893e4c38ed9afcdc60f4ec1435164fff80a7,0xfae9a006b40f46800ed00bca0203c04077dbeb08795f95ec1c7776077028060a9ac12c51825ff80b1,0xf620206173f4888251104a21fa19bf4337d9bf0833e03a7bf3277e64efa7260db0c12f71445ff80b7,0x104ef9eba34009283d2507a4a0674bf80d7b71f1012e0861c1b4d776cafbc3e04bfc1def1421ff80b9,0x128d1670dac40d58e92b26ac64906bde9d73886fae4e0565ba79a9024ceaae1fd0441940564bff80ef,0xef02203c63dfa88e9891d311efdcc0f897e62f09fde1251bf24b784f6fa8c60976c9a4d1441ff80ff], by decide +kernel⟩
def L2a_aux182 : {s : List ℕ // s.all L2a_aux180 = true} :=
  ⟨[0x11b045bc5bbb0b57fe72ffce60142c02857809efa45df482b23cc82e4d05c9a25b544b585474ff8111,0xf5451ea2a3f7f484869090d1f850bfbc97e3570699e12c7bf37788e5ef4d45fcdac04dd1454ff8117,0xfbc01fdf83ef30836e106dc1f49dbfe177c2eb0c5e618bcbb27d85a82fb12e0a83c15071410ff8157,0x90fd19ffa439549450924bd1bc5fbb25b62fbaf0576b938b0e5580d42ed5fe2f7fca82bd204ff81b7,0xf2ab1e55639f7490d7921af1e97bbd2f7821cb109c62138bed157da2b0325e1aa9c35531440ff81ff,0x82e4a70304e060a020149c715543e9f977a012ec3d5c902dea0f6ea52ec69d9cebc7b73565f7f8207,0xf23b20b0a41614813b1083a1f6a8c21ad8171efdb5e07fbbfa138117effc35f71cc15d516557f8217,0x106dca0db93d9127c7e4fc299e8dac223d8185704dee0cf9b9d9188a62fe44e09c1c5757141b7f8247,0xeafe22564408688269107ff1f3aac28717ea3eff1be1301c00fb81f4ef8325fd9cc126114117f8257,0x1075122fd244c6c8ae9919001d44cc84c57a4d6ef6cddedfbf7f37f016fba860e2ac0d19164f7f82a7,0xf7752101a4102c82fb906c01ed3fc0edb83cc3026a61164bd265842f2f886df97dc243f18057f82b7,0x102e8a05d13e06a7bb6507bfa005bc35437eeb3020e6041cc2713867a7076d6174ac2e95164b7f82ef], by decide +kernel⟩
def L2a_aux183 : {s : List ℕ // s.all L2a_aux180 = true} :=
  ⟨[0xf1c72178a3fadc8024920cb1f16cc30857e51f00dbe2923be0c382a3effc3607f6c290d18017f82ff,0x1026c9f6e13edc28178501559f624bec557ac870427e1a43b94bd8077b0365e10cdc281314167f8307,0x100ce1f4223e8448290905211eee9bddd37adef097fe1305ba9b97e7b6ff6d613b0c276112147f8317,0xf296a133b401aa823c50c52a02fec1ae57a9a6ffc3e271dbba6183402f99ce0e75c167f16527f8347,0xeb4120fe23fe58855310aa61f0b3c1b037bb2302cb61f28bfc4d8025af841e0bbfc0db316507f8357,0xfb76a072b40574815bd02b7a01a03e34e7f2fd01db609b9be82e7e868fc0f20f56bfebb04067f83a7,0xf6651f288408b08273904e41facfbf59f7bf1aff8161eeebbb857f6eb0a38e0841c108316447f83b7,0xf86d1dd423d1c48ed291da51f5adbeb5b7ca8b12e3625ccbe4d97c9b30179e2285c44ff16427f83ef,0xfcfc9fe3d413de8164cfd05a0930c09cd7f89efd87df3cbc1a41845ab0c1be0de1c133b164f7786a7,0xf9b89f37149caa841d5083a9f1cdbe39b8810b0af6615ecbc03b78076fe5260a96c6d4d12057786b7,0xf6ed9eddb40ade82b7d056f9f00bbe017796f30a156142abceeb79dd701fe611eec23dd12047787b7,0xb4a8969514d4e68b2e8f99b1ddf9bbbf3825c2ee895d370c119382326cd466424dc11935477db8801], by decide +kernel⟩
def L2a_aux184 : {s : List ℕ // s.all L2a_aux180 = true} :=
  ⟨[0xfea99e41b4011e80b950ee59eee8bddd1834d6fb2ddf655bc58d7c963068fdf9cbc29631457db8807,0xe9e1609e6c1a457e30709465f1593e2b2819d4fa3a9f7ab40081728730b3260299c38c91435db8811,0x104189f55f3f4727db35049c9faccbf0ad838a6fed4df749b84bd7fe7300a6e04efc29cb1455db8817,0x103ff1f1303f40c7da69071a20772bbd618317f0491e03efb6bd783486fa6d619a0c10e51653db8847,0xf5ba202fc3f2cc8219904331f0ddc0e2b82fdb03135ffc6bfc818165afcd1df709c1a771651db8857,0xf1ca1e394414c883f5107ea1eb0ebd61d85b46fff8dfff1bed737dae6f90560b9cc17391207db88a7,0xf8529c5013fcc284a3d01e59daa4c2a3d792e6fb92df71fbf9a17acf2fea7e161bc32971465db88b1,0xfbc19cfe743a5a82d750a469dde5c0b0f8637b010260204bf23b7bfb701a55ec6ac3a791445db88b7,0xf4359ffff40cbe815bd05e49f835bdf437f2f308f35fa22c0ddb756ef035360b1ac11b51661db88b9,0xed109da2140482863ad0c249f41bbe97b7bdcaf89d608febee3f7dc7f07f65f978c22791474db8911,0xeeb59dedf416327fd0d0b71a066fbdd9f806eafa205f776bfce780a36f9bb600d2c18851654db8917,0xe4f21f37841354822b90c55205e9bebdb7e433032260644beb1d8d432f170e0015bf9bf1210db8957], by decide +kernel⟩
def L2a_aux185 : {s : List ℕ // s.all L2a_aux180 = true} :=
  ⟨[0xed0a5da08c0625832670649df16cbe2e57cb63000560010bf3b67e784fa9620879410fe1804db89b7,0xdf769fdb144f928140508cba0693bed478359af98d60310bffb78074f02a05fe4abf5d516575b8a07,0xfcaa9f2054383a7e55502efa0695bed3f835a2f98e60312b8ae38360f087560a00c0d2914555b8a17,0xdde0a1ea93ea42869f51209a1b3bc36777c02afe0560d44bdcbf83f8f00d25f748c34e114135b8a47,0x1046f5edc9c0ac77c1230566e09a13eba684938fcd1a061e365b989427090d605e4c192b16515b8a57,0xe24adef97c94f78093b064de0b1c3a70887558fbd1a0e863eb558090303f26265fbf22914475b8aa7,0xf66b1dae846b98827690b321dd74c081182fa704d7e0193bf623799af14c35ec12c3e6114455b8ab7,0xe9889ec6f418aa8471508e29f747bdf7f7ca6300ea60524bf63f7cb970a37604fabfae514565b8b07,0xdcf29fa6b4458e828c50722a09f9be8c780852fb4060676c02fb806e70290603d6be4a914545b8b17,0x100c2a06bf3e71a7e3f504d6a071dbb0c37fce309c861390b797380146f5d962f44c0cc916525b8b47,0xfd91a25d73da567d3fd00dca0030be6ed7e96f0690e0d27b941182ae2fc41e1275c229f14105b8b57,0xe7dd9fabd4344a82cdd0be0a061cbb05987ed6fe25e0bc3bdf097c9caffc3e1691bea5714065b8ba7], by decide +kernel⟩
def L2a_aux186 : {s : List ℕ // s.all L2a_aux180 = true} :=
  ⟨[0xf4949f5a74881a887cd10f99fb9dba677926c2f40f603fcbc12b823df1a5d61150bd1e91807538ea7,0xfed61ff4740254804a8ffc79fe833fd067e4010196e032dbfc267feb8fa89206bfc10b5043b779001,0x1036fe0a15beee18004f000b6072a40e547f084fea51fd4a3f9cb7f396ff0ae059bc0b3d1831779011,0xfc1f1f83e3fe5c818c1057c1fc8abf9157cc3703b2e0765c02e3805aef61e60a1ec0ab91830779111,0xfa62614e3be97d8022300445ea064c7ea7a630fa4c9ef5f40aaf85edf08f4617bbc4495121b779247,0xfdb3a22f14038281cc506c59e308c39858010f01f5e0727bcdd9806f2f691dfa5bc388b1211779257,0xee70213944025081a790679205e3c120f7f7fb083860b3cc277d84efaf4d3dfd33bf4071412779347,0xfd35a132b4018a818d5077c9f8d6c33dd7c3df01b1dfe2fbe1c180d02fa53e0aa9c0ee71450779357,0x11314226284211884ec107981ff62c269d7d166fe64dfcc9c29a37f196faeb5fe46bfc8d164b7796ef,0x10390207203eb3c80d450673a13f4c01917f146fb1fe096bc0b9b81736f649605cdbf86f5233539801,0xfd991fb324008481efd017b9fdbd3fb7a7e72b01fc203f6c02be8057cfa97e028d4084d0471539811,0xfed41fda83fb5080c610324201dcc0a1980176ff2cdfe59c0a1b81436fb675fe5ac03151230539911], by decide +kernel⟩
def L2a_aux187 : {s : List ℕ // s.all L2a_aux180 = true} :=
  ⟨[0xe878a7a8f3d93e7c83cfdd2a09fac32618785f0ad6e0f53bd4e1869c2fb6edf1a9c14eb1213539a47,0xf4876678cbd21d877bb0a265c101cc5bb737d302a55f59cb4c0885350fdc3a198d4691a5211539a57,0xf796a258d431768789510ad9e86dcd5c378222f97d5edc0bdb8387b9ef95a60322bffd91212539b47,0xf7e7a03013df9e861cd02979e23bbeaff7dcab0ef760ac2be6a37cd46fc1f60bd0c17ad1810539b57,0x1071f2479e3c42077a90fbb81cf2ac43197ea070241e0e19bcfe782a2f015360ca8c2c7d121daba007,0x1367d2638e2d6de64914e26515612cadb5802170356649aeb1a0f659cf17b9e3d7dc80415675aba011,0xf10322a3c3f8807e35108d01d963c404b7e46b018e60cb2c13e5843a2f4eedf3dfbfaeb1819aba047,0xf67c9e6003d9f28415d017d9ee49bdc93743a3155060df0bea8f6af42eec3627eac6319582daba0a1,0x100009e86d4000282f2d05e29fc32bf8657c9b704fde06c5bf49d7dc4af604e04dbc073b1229aba0a9,0xfb87a070b3e15e7f1e4fb0f9d2edc08277f0bb08ee60ea6bf6bf7424ef9bd60c4cc1f051225aba0b1,0xfb869f70d3ea36846ccfe3b9e679c1a637e593001560dbcc054b7c90ef7fc608c4c17e91461aba0b9,0x11940e3c23b5d396ed4efa74da858472f075494f12ea12362ea757b93b0bd3631bfc76d55234aba111], by decide +kernel⟩
def L2a_aux188 : {s : List ℕ // s.all L2a_aux180 = true} :=
  ⟨[0xfd399f41f3e8267ff74fdb49cb06bf8717c9b71d93e06c5bffc575412fbfbe10c3c27f31824aba1b1,0xfb061f60c3f8b48209100e51d6fbbe3977f95b0af2612aebf0c177642f1e3e12efc38e71660aba1b9,0xfa4822df03f9a07e59109181d2dcc50e97d6f6ffdfe0955bfbdf8821ef6555f6acc0085165d2ba207,0x10067a3a2f3e1227b49502f89cd06c453d7ee4f02cae0f2bbef0d8687af989dfd15c0d5718192ba247,0xf545223ea3d5147d950f7fd1d730bae61860470b0ce12e3c074372906fab163f54bf389122da3a4a1,0xfdc41fec43f71081d4903a91ed56bdaad7e76f08b4e0e33beeb37d076f48a61830c01451829a3a4a9,0x10163201823cfec7cf0103761e49ebfedd7de0f0788e0bdbc1a877639eff7f619aac06c11825a3a4b1,0xfe311f60e3ec048073100e61d2bdbe7c3801cb0c00614d0bec7976db2f401e172bc34b71421a3a4b9,0xfdf8218b23c2587b3d8f67b1bc99c111f802c30b266131cc19a56e9f2ff46e1753c285f1424a3a5b1,0x115fc204083f25072f68ef831b821c1b7381753051b613ccbc2857919af2ede19bfc46ab12358ba811,0xf1f89c7c53ebbe8386110a21e64ec3f5d7a3cafa0bdfd4abf639777a2ffd361872bef3314658ba8b1,0x102f61e9b44128076fc8f78f1bdd2c26d57c7fefb30dfff7c033b73a76f4cc61d7cc4e2512348ba911], by decide +kernel⟩
def L2a_aux189 : {s : List ℕ // s.all L2a_aux180 = true} :=
  ⟨[0xf9df9fa253eb6e79fbd00c09c48dc01337e2d301be61180c1a1f72a770b3260464c131914248ba9b1,0xfddc5ebb6bf7718048b00945dda13fdc67df1cfdad2195a3d8057acb702a9e0679c11c1166583acb1,0xd75762f12bd74f7af6b12af5d36dca7a36d832e1995f314bc23078460fcda220634540a583923b001,0x1093d205ae4474472790eb581c35ec31ed7f7af0126e0be3bdf07785fee1a5629fec5a69183123b011,0xd8041fe08404c8873f918152064bc1bc77651aeed45f3fec1e11837430166df529bf0bf167023b111,0xfca1a2a6f3f29e7d78d07579f93cc2e6d7c0aefd16e03c3ba5b98a1d2fadedffbfc12ab121923b247,0xfcb51f96a3f2d4814d10c301fc36bf86d7c9af04fce06c3c01cf8039ef95160b6ebee09182923b4a9,0x10010200204533873f78ee551d5b3c09e780dbb00b861166bdf117be22dbe6e24e1c436f147103b811,0x1048be0917a8ab57acd7125cd8441c24277e99303c56375ab857670aed2ddd9dcb03ccc8523003b911,0xed461da8c3e77087ae905c71ea0cbd4198440701dbdfa21c0e4781c8eecdf5f3b6bd441183488e911], by decide +kernel⟩
def L2a_aux190 := (((L2a_aux181.val ++ L2a_aux182.val) ++ (L2a_aux183.val ++ L2a_aux184.val)) ++ ((L2a_aux185.val ++ L2a_aux186.val) ++ (L2a_aux187.val ++ (L2a_aux188.val ++ L2a_aux189.val))))
theorem L2a_aux191 : L2a_aux190.all L2a_aux180 = true := (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux181.property L2a_aux182.property) (L2a_aux17 L2a_aux183.property L2a_aux184.property)) (L2a_aux17 (L2a_aux17 L2a_aux185.property L2a_aux186.property) (L2a_aux17 L2a_aux187.property (L2a_aux17 L2a_aux188.property L2a_aux189.property))))

def L2a_aux192 := L2a_aux41 633 15993 0 17 0x388d0fcac4517228bad11cc20280004000200010000800040002890105fe77323b991d4acee64a240417f9dcc8ee64752b3b99200010000800040002000100008ed347699d2f4e97a84233a5e9f959c4684517228bad11cc20282ff51201dcc8ee64752b3b9920bfd448077323b991d4acee64800040002000100008000400023b4d1da674bd3a5ea108ce97a678c33c62a25911cc7fb63fdb1b5c4dae2941d4a0e9fed8fa5c7288b944648cb01a383f5c1fae0001000080004000200010000678c33c622399512c7fb63fdb1ca22e51180d1c91960fd707eb800040002000100008000400020455022a78bd3c5ea13fd0eba7d18be8c5f462fa317268cc9ad72c4b962a2b351599a0913228 5 22
def L2a_aux193 : {s : List ℕ // s.all L2a_aux192 = true} :=
  ⟨[0x3f05bb05588bf05bb0a4bdbf05bb036ba3f2200fc8803e52dd06cd53ea246fa891c38a26fa891c1ecc2523fff8000,0x3c75310715a41c5690715a41c568fa1d8c0593b0164ec0405707f9cc02897021a1c08686f6096c0c17e569fff8007,0x3f931af4df4bff093101e1c2052b06eb6bfa642fe990bf32cf08f20bf27e5078293f27e4fc9f9417fcc582b7f8008,0x3f4c48fe0923f4c490286e40a1b900ff9bf588efd623bf67e30a1a9c04c2b02110c0ba42ff983c163121a0b7f800f,0x252d1494b4559c22d612535e6d4c93fddc9c4cf32a1fcd8e6b48157c7cb1712f35c7cb16705b4c7cb17d227ff8020,0x3f1ea50072a4084950273a408494ff292401015004053ff731015063fdb61006b3401accff6d84038482207ff8027,0x3e7380f1af042d6a106c1c442df10351ac0041aff5d8bfbe7f0ec56be7f1f08841be7f1ef864ac4487652237f8028,0x3f8ffcfe9154060ad011e3407f2500988bfa82afea0abfe8cf03b02c052b3004a6c0129affc27c09e7218037f802f,0x3f723cfdc8f3f723cfd64742ddf4ff00cc0fadafa346be9c6f096cebdbbf30a128c21c1b08adbbdbbf21461ff8060,0x3e2d0500dfd4037f506a19418dacfe309c10206fb9a5c05f53027f1bfcf6eff3dbbfcf6f03374bff4765201ff8067,0x401416ff1de3fc77900645407c6f009abc012f1004bc403343009173fd8e0ffae4bfeb9300894c054ca02217f8068,0x3fd362ff4d8bfd363014e8c29b2900aec40e2c2feb4b3fc42b06d18bead1d000aac002ab02fe6408b4e28017f806f], by decide +kernel⟩
def L2a_aux194 : {s : List ℕ // s.all L2a_aux192 = true} :=
  ⟨[0x3fb9e8fee7a3fb9e9002e1410cdd0035b3fb4a8fed2a3fbc5302fe1bf61b50103f4040fd029b4c013ce02213f8078,0x41105d01e6740799d0843740799cff788c0dc7b0371ebf158efdd4ebe16a301ee4c07b92ff007c0b68a545ef78087,0x3fb858fee163fb859003764110c8fd55bbfde26ff789bfd5db01aa3c06aaaff80ebfe03affd15c0890a1814b78097,0x403b64fc4f9403b650243940d08cfeafdbfdd7f011cfc0909affcafbfe846ff27bc05f16ffa46c072be1686f780a7,0x402b96fc40ec02b970275fc0eae303e36c042d3010b4c020d6ffe37bf765900f573f220102f7c40f60412227780a8,0x4014acfe2514014ad01a8b4059f4fec39c0083700567c03ebb006f7bfe446fe99bc05b16ff9acc04f3e16a4b780b0,0x3cbd00ded6e3cbd0108d7454e4c0a9cb2bcd3f3425fac5b8b6ff386c354d70a561c29587105e2c33436d644b780b7,0x3e2965022b73e29650782541e67cfe426beca6afb29ac2851f03136c058fafe4b2bf92cb055ddbf97325640f780e7,0x40a769029da42ede107f4840ad9901c9cbe5ddaf9776c211870ae70c1c7defeafdbfabf6fd180bfee3e52207780e8,0x3da7c102c7240b1c907e32415428ff7e0bef6c2fbdb0bfbfff0c9f8bf671efc4b1bf12c6ff214c2af7e1820b780f0,0x3d9bb0fef723fbdc904cf640d690fe4aebf62dafd8b6c02e8708b70bfbff6ff749bfdd2701372c02aee1a00b780f7,0x400b95002e5400b9501f5f40c9e500eebbfe6c6ff9b1c01d4affe9bbff266fe783bfb4170044ec1147618203780f8], by decide +kernel⟩
def L2a_aux195 : {s : List ℕ // s.all L2a_aux192 = true} :=
  ⟨[0x3f3c0503a8f40f2ad01bc33f3c04fbd4bc0c28f030a3c045bb012b3bf250f019c1c05e9701d66c07aae121ef38187,0x3f8a04fe2813f8a0503cab40e54504c61bfa666fe999c079f2fee3bbfbd96fe2b9bf8ae7056f0c013461a0a73818f,0x3f1e24fc78941ab65077033f1e24ff89abee5630651ec0374efe280c0428b029b6bf458302425befdfa5226f381a0,0x3f3464eadd34634cd0b59f3dd4a4deadfc5799f15e67c1fa5b0eedbba0e7efd4d3c7dc9efa52ac61e6ed206f381a7,0x3f3b6105519bf9f8105617414008fb381c09b89026e23fa2c502e413e8e18fa38641fc23045384144b62a227381a8,0x3f1a10fc6843fe4011e38047a2891865cbd3baaf35acc16e5304a8dbda33ef0389bba92f323e9c0728ab2027381af,0x3db2b9002de400b7919c403e12a107e6ec1f9bb07e6ebc07d6f0450bece7efb39fbece7f17de2bece7f16a0f381e0,0x3f8676ff24dbfc93705ebcbfe5b6fca8fc09e0b02782c0492700992be3dacfec5e43a695009ef4004e01440f381e7,0x3fe1c90092240248901e82426ad1022bebf9e62fe798c04da700ab2c03e3effa79bfe9e6ff1fabfe7ce18207381e8,0x3fbf3cfefcf3fbf3d0226940796cfff1fbfe1b6ff86dc0183affd57bfeb4f00b07bf96f7018a8bfcdae1a203381f8,0x403dc6fb9f1c0212300f71c03dc6ff7d3407650fcf3d3ee39106aa53c3d47094abc252af00fb2c2a14e721f3f8207,0x3cff6902fb63f71790422e4108b903b14bed7bafb5eebe828f0ff94c0f2df07e15c0e73efff34c251ae580b3f820f], by decide +kernel⟩
def L2a_aux196 : {s : List ℕ // s.all L2a_aux192 = true} :=
  ⟨[0x3dc18d024e940c0fd0650941942500352bf7f8afd3b2c0417703568c0050b00142c0050afeaf5c0400252073f8227,0x3f7864ffbd740491500bfd40a6d500fafbf8d36fe34dbfcddb046f9c01266ff8a1c04527008cac0862e12033f822f,0x3d71910475a411d69059ba417b28ff7b4bf2d4afcb52bf6def09e76bf9dfefdb87bf6e1efebb0c2390612013f827f,0x400aad008f34023cd01e534023ccff5d9c05e6f0179bbf948affff3bf7eef012cfc04b3f00330c05ee6145e378287,0x4043e4ff3bf3fcefd02659408674fddfabffef2fffbcbfe30f01df0bfbe5301204c04812fd6e5c065321814378297,0x40087afc7d4c22f2b0423ec22f2af6b7bc02c770b3cbbff53306cd3bfce8903d8e40f638fa27b41313054463782a7,0x3ecad6fb2b5c0d40afc815c1e732f70d3c0d61703585c092af049d8c0603d026fc409bf10094140b9b816443782b7,0x3c6e25075bb41d6ed0fb6b3f3434f7278c374c30dd30bebac6fc6fcbce71b06c80c1b20305813c1c17a521e338387,0x42d9d6fc44dbf1137136b5c1379f0b8eb3f6e64fdb99413d78f64ec4343e6fe76bbf9daefbebec01a52520a33838f,0x3a7f2d07a0a41e8291480b42112d02570bcc55315b88bf44e2f5709bec7d304b88c156a303a8abf016e38063383a7,0x42a8bd0374b40dd2d0776b421a6d037d1bf1266fc499bff85307c4dc013e6fc5b7bf16deff632c1d1ae52023383af,0x4005dcf900740e8ed01b6f3f7a7505539bfd66f021abbfb7d2ffa85bf997702c5bc0decf024b4c0c516120fd78407], by decide +kernel⟩
def L2a_aux197 : {s : List ℕ // s.all L2a_aux192 = true} :=
  ⟨[0x400706fce94c189fb043b2c01a7b022594014cd0363e3ff630fee5440099eff4c2c06e86fed1bbff6c61807d78427,0x454914f170740af3506bed3f9fcd0d77dc0a326ff25dc05e62ffd73c178af0eea3be8dc6fe82cbe10865a23578428,0x3fa800fea004078b1005a84078b0fcb84c04713011c4bfc0f7016aebf86af009bbc017ef0001cc0b3561225978430,0x3f2b08f410a412cb102c604152c0f9689c11d9f07059bf955303d4bbf693302662c168d2fe44dc0f1121205978437,0x415814fde1d3f5d74fff53405c4500828bfc0e300dc6bf6f6b02eefc16e8b03cf2c00ffb010d6c1eea63209d78447,0x427e94fb79d3ede75081e73ede750864cbf632afd8cabf912700b0ac291b2ff6eabfdbab07745c0a4aa5829578448,0x408228ffb583f84d9024263f8da90251fbfdd8701009c01e2b01817c0e412fcc64c09693025c5c037f21461578468,0x3fe724fd25742593504cc13fdaacf49d6c13d2304f48bed0d705e06bd3cfafeee0bfbb82fe10fc40c425461978470,0x3fa974fdfbf4084450088d41985cff686c03cab00f2abf6de70169cbf85830140ec05a5b011fbc116921221178478,0x4081acfabd141525d035cb3ff64505894bfd73301738bfbae6ffc43bf229b00d36c068af004fbc04a16120ed78487,0x410ba4fc5e53f17950200f412d6503991bf5b26fd6c9bffa0303f4fc1d96f01225c05cd70013cbf1196182a578488,0x40146afa6cac0ea3701be8bfe22b010bfbffedf022acbfe04300651c0aa150085240ad1d000ab4035f81206d784a7], by decide +kernel⟩
def L2a_aux198 : {s : List ℕ // s.all L2a_aux192 = true} :=
  ⟨[0x3f751afad25c045cb02243c0d3eaff2a34011a4ff2ba3fda3d00b184035beffd45bfae5b01d70c0097218049784b7,0x405f9cfd89340c1650118d3fd43500b94bf784b03e96bf5d0f020a6bf161b02d74c0ca13024f5c0c97a1a08d784c7,0x403cd2fef8abfff3b001d5bfff3b0128d3fef30ff7be3fdad301cf6c04507006b6c01e3b0027740243c02285784c8,0x433200f99a23f1740fd9c241b72903b70bed92b05e44c00b1f06d02c042ff02bcbc0af2f062fabe695e52205784e8,0x3f9530fdf764052f1031364052f0fd487bff7ceffdf3bfdff30248bbffbb2fd16ac006b3001cdc0b50a14609784f0,0x3fe9d0fcb283f9588fe97041c478fc222c085f30217cc0496f02666c02af6ffc49c0f5af016c8c0970e12201784f8,0x4084f6fce21c0e35f01a0bbfbe73039b23f5ba902a064033b500ca3400d23009c8c0b3db022c7bf4662182ed38580,0x3ffa80f95a0417991044303f7c9905b8ec004030159abfe206ffdf2beef7f0206dc095f701b4ec09c1e120ed38587,0x44508d00423bd9b730ee3d3d9b731087b3e56eafe023432322fa478c4e0f4f729e3f15f2fbed7c178cc5a2a538588,0x43a7e0f48f2416b1d0a84c416b1d0f312bf2aeafbd55bf91c8fd5b14072deff8cfbfadab012874044ac520a53858f,0x4104ed001e7409305005f53ea524fcc84bfc9830190cc0b68f02de6bfdaa304330bfc60afe753bfdaa21828d385c0,0x3f655f03123c1002303531bee776fbcf3409a450284140718901ae63eee5f02385c094d701b06c0a1be1208d385c7], by decide +kernel⟩
def L2a_aux199 : {s : List ℕ // s.all L2a_aux192 = true} :=
  ⟨[0x4205c2fcba8c00b2303259c043f2f5208c19ee7075edbf24d307fc1beaa09105873face4ff0763fc4ec32285385c8,0x3ff47cfd67340b519008e33fb589020d0c0131b009f1bffcfb0073bbfb34b0118ac05ad700c02c04ffe020f178607,0x38e83af0ec3c9e92f2b7b3c6603704cd53f12551076f3e2cf8ff152439dbeea7fdc9170ae6ea6bb52eaf207178627,0x3e721d020ff4051d5048bf4122fcffb9cbf8eb2fdc8cc00923011fbc0c8dafe5fcbf7b730064ec012d63205178637,0x403020fbeb0418051021683fb23904126c00fc301faabfe707001babf525f011c5c08d9700af6c05abe120e178687,0x40c88cf81dd458c9d00b77402ddd0460fc0889f07d47bfe5eb02377bee0fefe34dbf8d37039edc18faa52061786a7,0x3fc240fa338418b31037703fa759050bec04e2301bf2bfc266ffe02bf091f01da5c09197016d6c08a3e120e138787,0x40c518fdd3440598104ce440598103d7bbfcd1eff857c015bafde2fc087daff6ecc01d2b00abfc01292120a13878f,0x3faf10fad424373f10076c3f554100afabda6c3041e0c0af9f05114bf2bbf097e1c10716fc2aebf317616a7d38c20,0x3f9264fbe27c206d900c09bf94f2fdee5c030af01ed9c023e300e37bf693700ee2407f9900baf4043b80207d38c27,0x3f4b9cfe9c441e621061043dfc14fbcc4c06787019e1c018bb035a8c1e2d6fd420c14de6f8ecfc14aba1223538c28,0x3ff0c6ff118c04f6b00678bff0c6ff7fcc0016700059c01e23007cbbff5a101735405cd500ceb3f276c1a21d38c60], by decide +kernel⟩
def L2a_aux200 : {s : List ℕ // s.all L2a_aux192 = true} :=
  ⟨[0x409fb8fdc46407661005143fbed1001c9c069b701a6dbf9af301f57c01deb00eccc03b3300a31bfdc921461538c68,0x3df415016a1415fcd03f6f415fcd00b12c018a300628bf49df00b12bece02fe8b6c1c7aafe41bc1690a1461138c78,0x3f1e1cf85f943f985021b13f2b9cfbd30c04dfb039b8c0727f01bc8bee9030222ec0db23019afc063621206d38da7,0x4076b101dac407a71043ce3d1248fef59be35e704875c0952b02613bffb8b00dd6c0375afe7abbffb8a56a0d38de0,0x40f5b0fe8704014c9009404014c901411c0209700825bfe41300d0fc01112ff858c07dc30104fbf3d7a1460538de8,0x401c54fdfa340163d0071540163cfd209c06cc701db9c00b9b0201bbfc36efee19c0838f00610c024ee1460138df8,0x3f6a98f97f2442980ffafe3eb590fba68c0c73b02fd0c09a83002efbec4270286fc099c701d41c0c72a1807138e27,0x40ab84fd8193f606504d373ffe7504670c034ff00d3fbffec2fe8d4c15d22ff8c7bfe31f01088bfe6b2120bc79407,0x42c12903c4640f118f4d7240f11907ec13fa1c0fe8703f6080fefcf3fd6d0fb0a23ec289115603f2750222b479408,0x45bc58faea23eba88fd6623eba891b6bbbf06b6fc1adbfe8fb0607fc39ef3007c8c01f2308781be46029223479428,0x43154d0b32f407294fe0874072950bc8cbe73b2f22cac1a0ef0a426c3d592fb158bf370305361bda9825221479468,0x3fc268ff6e23fdb8900c42409318fccfec042db010b6bfc1cf015a0c0280effde7bff79eff94cc093061461879470], by decide +kernel⟩
def L2a_aux201 : {s : List ℕ // s.all L2a_aux192 = true} :=
  ⟨[0x401710fb1e83ec7a10530440f690fdc47c0ee8703ba1be3e8b0408bc0904b017f6c05fdb0135bc0013a1461079478,0x451370f91a4be46930f0fec399b9104723f67d4fd9f53eb80cfeb9e432d7efa0e2be838af74f0beca2e580ac79487,0x40999effe7abff9eafdfaebff9eb057b03fcde8ff37a3f8fc1020d8407e9f01706c05c1b03263bffd7a122a479488,0x40f8a6fe744bfd7f30160cbf9d130718d3fa7d0fee203f7b6702a0fc124c700b63c0744affc1d4006d022224794a8,0x4238ed00c2740309cfbc113f660505184bfb53afed4ebfb48702382c0609afb55ebed57b04ccfc0609a122ac39580,0x4266ccf13773c4ddd0e9e1405f9d12bb8bff20affc82bf77d700e2bc4aee2ffc82bff20afddf5c038ae520ac39587,0x41b1e905fae41ade0f814e402408fe27dbfd3f7000c7c06c5b042c5c0ce9afcf70bf0e9b0599dbeaffa122a439588,0x3f953b02c1cc0b072ff7dbbf953afafbbc0c43f0310fc04a0b08209bf5ea10af1e4163f0fd7a83dc3b85833c39800,0x3f930d031af40c6bd012e33f07a4fbf2fc08bf7022fdc05c7b02487bf013f020bdc082f70183ec0969e1213c39807,0x3feddd01311404c44ff4453fbaacfc9a6c089f30227cc00b6f02766bf703b0376cc0d392fff83bf703a1472c39980,0x3f86cd0298f40df3d019033f08e4fb817c086d7021b5c05e1b0269fbf195f021b5c086d701786c09a7e1212c39987,0x3f7a1d034a340674cfeff140122cfd47dc08d2f0234bc00c2302835bee6b70234bc08d2f00308c0a0d61653039a07], by decide +kernel⟩
def L2a_aux202 : {s : List ℕ // s.all L2a_aux192 = true} :=
  ⟨[0x404eb4fc655410a7d0238b3f2be4fe1debfe7caff9f2c0b64702dd4c145530177ec08d22fc9cfbf542a1463c39c20,0x409b32fcdaac0a91302b4fbf36ab00c6dc01347004d1bfedaf02098c0fc810054a401528fcf474011fc1823439c28,0x4054bcfd1af40b8dd010853f9624fea21bf89cf0153dc0679301a27c175e6ffab1c06c0eff082bf389e1822c39da0,0x40e31afe931c0e806feb3ebfa4c700bebbfe216ff885c020e702d66c0bf94ff3d2407a010028a3f70a81462439da8,0x3fd2cd02b3d40acf50105b3ebf14ffc7cbf97e2fe5f8c075a701dacc0019b008d2c0234afed27c0019a1821c3bc60,0x40b15cff41d3fd0750097d3fd07500b80c042db010b6bfc1cf015a0c03323000acc002b2ffc11bfa412146143bc68,0x407b68fe08b3f822d020ab3f822cfcd26c0b7bf02defbf349b03cadc0996700205c00816ff434beec36546103bc78,0x4088d8fd7083faa81028c8405c090303fbf843efe10fc04feb00f45bfdaf2ff6bcbfdaf300febc0548a12227c4028,0x408b48fdcf43f73d102eb4405e7901438bffc8afff22c0afa6ff33ec0489efd2bdbf4af7005a8c0c23612207c4068,0x416aa0f9f223f82f0ff21a4250f900cf5c033d6ff0ffc0f862faa07c17792fb596c26c2b00cbdbe897a56a6f440a0,0x41761ef95cbc078cf03aadc07803062b23f4098fd026400c4502079402b5b07d35bfd702fed41bf227618227440a8,0x3fc5e8f5b983fbc11044724237f8feedcbf4b9afd2e6c164eefd796c0a696fddfdc02d2f0485cbf1ade5464b440b0], by decide +kernel⟩
def L2a_aux203 : {s : List ℕ // s.all L2a_aux192 = true} :=
  ⟨[0x411a0d04335404df50653d3dfb1d0dacebf2352fc8d4bfe2b6fbcf0bf9e62fd282bf4a0b0025bc248821660f440e0,0x41abeb0322dc0c8b706b21bfa81b0f23b3e1d20f87483fb0ad06dc940e3ab00ebec03afaffeb3bed1e238207440e8,0x403118fe3573f8d5d01090406d250021440168effbe2404f3afe6843ff98d001f2bfe0c50101dbfb7980660b440f0,0x4150f2fa9dbc0876f02e05bf640efc857c085cf02173c0ba67001edc1a284ff185412a84fdb1d3e3a5c56a27041a8,0x437d14fb537434534fa6913de74d0cee3be9a2f0d927c08172f170fbf0516fb0b9bfa62701b18c36296546ed44480,0x4448e4faf5b401384fd5b93ed1dd0bffdbe5e96fceadbf21d2ff283c2725efc57bbf15ef043d8bf3c76522a544488,0x40c168fba103fe90902c644219490583bc05446fd4dfc02b8afc8fbc109eafff50bf7ecb00c79bfa4121828d444c0,0x40aaa100bdc3fb23100fea400f610189cc014db00386bfec1f00984c08626fed23bfd4fefeb10c049c618285444c8,0x41df88fb026408a91055083ec09900cf7c14caefd69fbf5a43052f3c118db0547ebf899afcc6dbf2afa182a504588,0x423398fe3d23f8f48fe3d23f8f490658bc00b0f002c3c056e2f7c71c0b1d2fc83ebf20faffc77c1b65216aac45480,0x478ca6f322bbcc8af11897bc3a171accb3ede54f7f283db0b0ff8b7478fd6f8ab1bf0c7af3f48bf2f4eb22a445488], by decide +kernel⟩
def L2a_aux204 := (((L2a_aux193.val ++ L2a_aux194.val) ++ (L2a_aux195.val ++ (L2a_aux196.val ++ L2a_aux197.val))) ++ ((L2a_aux198.val ++ (L2a_aux199.val ++ L2a_aux200.val)) ++ (L2a_aux201.val ++ (L2a_aux202.val ++ L2a_aux203.val))))
theorem L2a_aux205 : L2a_aux204.all L2a_aux192 = true := (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux193.property L2a_aux194.property) (L2a_aux17 L2a_aux195.property (L2a_aux17 L2a_aux196.property L2a_aux197.property))) (L2a_aux17 (L2a_aux17 L2a_aux198.property (L2a_aux17 L2a_aux199.property L2a_aux200.property)) (L2a_aux17 L2a_aux201.property (L2a_aux17 L2a_aux202.property L2a_aux203.property))))

def L2a_aux206 := L2a_aux41 5941 5941 0 6 0xd164d3a288208208208208208208208208208a669a8a28a669a8a25b4a284d39a28a269a9a28a269a820820820820820820a1c95c956b1c71c82082082082071c920824a1c7255a571c82492082082082072895695c72c82071c7285a5725 5 10
def L2a_aux207 : {s : List ℕ // s.all L2a_aux206 = true} :=
  ⟨[0x3fafec0701c06fe40501405013ff02bfeffbfe063fff8000,0x3e6fcc0b05c16fbc1304c0701bfd053fcff3fc260bff8001,0x3bb12bc700c3305c2ef0c2f08bc50943d0340c58817f8007,0x3d30cbd300c6f053c0ff3f11741af4c32f4c3e56827f800b,0x28f0fc5703ccf16d4ae3bfb0ac34e93a516488b2087f800d,0x412e6c1ef2c4f0fc02fabf7174110a3bd0748252007f800f,0x17b7bc2727d2ef5494b3381a92f307c1ebceef7a150f8016,0x35b09b9712cb6fe4291c3a5043eee6c72f5c425a410f8017,0x3f304c0301c1302bf2fbbff0cc18fa3fcfa43412260f801a,0x3a321bf6e5c56f23c8f24711c47ee0c2b0ac2a5a420f801b,0x3bb00c1aeecb711bf2fcbc30bba0f4401124485a440f801e,0x3cd053fd0142502c16fbbff01c06fbc0301c0e1a400f801f], by decide +kernel⟩
def L2a_aux208 : {s : List ℕ // s.all L2a_aux206 = true} :=
  ⟨[0x372e2ccf15c57083fd143d9024270fbd2f4c265a0677802a,0x3370fc6324cc2fd3a1333a0eb3e6f9b9efccbe5a4607803a,0x3f8fe411043f902be704416f8387044230a40a2475778042,0x395094251540d05bc2f0c5314c7af7c32e2c62562407805a,0x3c305c0b0bc2f0cc1b06beaf7b94fd3f5124482895778066,0x27709d7721d8f17bb6f3c0b1ab4ceb49cdc460b60477806e,0x3cb0dc2afbc1f14420f03fcff3870ebe711c4658d5078076,0x482f3bdadebdb21c56dfbf70c919454312d4f0b8c1078077,0x35d433a50150cf7bc6eeb7f03c4f07c2b13bd6b60407807e,0x3ff013e10bc2f0a3ff02c10fcbf8fe3f90441026a277808a,0x3a339c3276d0b22b6ad4caef5cdcb038dc4309762207809a,0x380ec411104d0febd728bb2f8bd30fbdf03c3e5a420780bb], by decide +kernel⟩
def L2a_aux209 : {s : List ℕ // s.all L2a_aux206 = true} :=
  ⟨[0x3f3023fd0441100bf4fec0700408fec00fe3fe04607780ca,0x318f657cea4a505bcef0bcf0ebe307b8f13cae5a200780da,0x3f314b7aeaca6f8429013e10d39908c4714c1658d00780f6,0x3fcff3fd02408fe40501405013fd02408ff3fc060bbb8201,0x4010040100400fe40501405013f9014050140406033b8203,0x3bb12c1afdc62f04390e3d91a3f6f7bdefdc6256093b8205,0x3f506418f7424fc415053fd0b3ecfb3ed04440260a3b8209,0x3f300c0b00c02fe4050140501406fec0300c0206023b820b,0x41307bbefec42ea4150b42d0b3cf0bc2efcbf224483b820d,0x3f10542cfc3f0f34090e409023ccff3fd0842026038b8211,0x3e6edc46f9c52df455153e9153af09c26fdc6254570b8212,0x3f700c1afdc02f74010640d063e6ffc1702c1626030b8213], by decide +kernel⟩
def L2a_aux210 : {s : List ℕ // s.all L2a_aux206 = true} :=
  ⟨[0x3ed05c16f9c1cf5bfafec0d10c0f02408fc42624460b821a,0x3e705c3af8c06fac0300c0309c10f53f90242c16020b821b,0x33105445054e0e9c8b25b5f0dbe6e1bc305ca6b8c40b821e,0x422f0c3b05c52e041cfb41d073e71ac3af9baa28c633822a,0x3e702c3b02be6f84050d405013daf6c0b02c2e2457838230,0x3fcff3fd01404ff40902401003f901405014040443838231,0x410fe440f23e0f04150b4150b3b8fd40d094242617038232,0x3ff02c0afcbf2f9c0b02c1705bed01405044102603038233,0x408fc40908438f9421023f0fc3e50240902438244603823a,0x1dad9dbed9e36c9bab2cbe75cb41005c90f509720433826e,0x418f43e900418f942102409023d50a429043f826128382b0,0x42ce73fd05414e742102421083c11745cf93e426028382b1], by decide +kernel⟩
def L2a_aux211 : {s : List ℕ // s.all L2a_aux206 = true} :=
  ⟨[0x40afcbfb00c0cfe40d013fcff3ef02c0b02c0004520382b2,0x41d013e6f9c2f043feffc050bc10f83ff0142e260a5d8409,0x468fc3a8ea4b116c12fec6719c2ee1be714c52b6085d840d,0x3e8f743cf7448f4bc706beb15be70ec2effbfe54670d8412,0x3e6fcbe705c17034310c3e8fa3defdc0306c1a26030d8413,0x3a710c72fbc130fbbaeebeb15bbd0d404fb43456050d8416,0x382e9bd71ccaf11c52edb4b05c44e7408f6468b6040d841e,0x410e641110470fcc3b29baaf6b9efcbe705ca65603058433,0x3b2f2c2b1fc12f9bff1abe6f9bc0ff450f34385625058452,0x322b9ca346d1b0d458c54d0ce522f4db31bc27760455846e,0x3b111c2f11c2f0abd101bd101bf6f341af34622605058476,0x39ae6bef07d270141d22368f537303c4b0fc9e5a0405847e], by decide +kernel⟩
def L2a_aux212 : {s : List ℕ // s.all L2a_aux206 = true} :=
  ⟨[0x40b02aeb02cef22c5b16b7716d40c95110b42d16aa558488,0x49707bd737c9715ba2eeba336c4d04428c2428b8a85584c8,0x3c6e5beb33c56f8c36e6c2afbc64fe440ef3ec56a05584ca,0x3fd01405013f4fe40501405013f500409004100625588502,0x3fd023fcff408fe40501405013fcff409023fc060d588504,0x4010040100400fe40501405013f901405014040609588505,0x40cf1425033f4f642d0b3fcff3a50a411044282605588506,0x416fcc1705bb70ac0701c0701bccf341505474562c588508,0x428fe3f8fe3f8fa40d0340d033f1053e505414260c58850c,0x428fe3f8fe3f8f84050d405013c9073ed0741c260858850d,0x3f0fc450fc3f0e6c071cc1304b92f3c5f0bc2e5465088512,0x41cef43507404fb3f904411043c9133ed0d4042625508542], by decide +kernel⟩
def L2a_aux213 : {s : List ℕ // s.all L2a_aux206 = true} :=
  ⟨[0x3fefcbff08bf2f940902415053ef07c1304c122609508545,0x41af9bfb04bfafdc0f02c0efcbf5073e903408162c508548,0x3f8ef4890d3c8fbbef0dc36f2b2b09c030cc325a2450854a,0x446f9be711be7023e511444fc3befec0722c06544c50854c,0x404f541d04410fe405073f8fe3d50a3f9044102625008552,0x3fafdc0f02bfafdc0701c0300be90340d0140c0605508566,0x40ef9c0505c0cfec0f043fef9be901bfd04c04020450856e,0x3e9123594232908bdae4c1705ce6d9c9ed0d22b6285085c8,0x3cf08b6f65b9edbc5f29bb6debd4d14ad074dc56a05085ca,0x3fcff3fcff42cfdc1b06c0f03bdf00c0303c0e260a198609,0x3f8fe3f902408ff40902401003fd02409004000443098613,0x3f4fbc1efbc24f9c110d3ed08bccfc41b0243e260609861a], by decide +kernel⟩
def L2a_aux214 : {s : List ℕ // s.all L2a_aux206 = true} :=
  ⟨[0x40902408fe3f8fe40501405013f0ff3fd0340c0449188705,0x4010040100400ff40902401003f50040102408060c18870c,0x3d2f1c62f4c6f00c02fabdf03c2cff3f1053c056a63f080a,0x2850d434ef59ce1b6305bff2cc16fcb6ef3c0ab2043f080e,0x3f6f9420fc427023f6f93fcff421023fcfdbde220607083a,0x38b00c2100c5101bdcfebf504bf9013d4fb434262437084a,0x379024810248104c0710bd308bd6f2c06ffc26368437086e,0x3d30cc030cb96fe45ef546b1ac42cd3ef393dc5472b70880,0x3d8fdc33024210dbfb04c0100422fcbe711bce2472370882,0x51ab3c4f1fc7f233e502474ff42f35c3acfb3eb6a237088a,0x404f940cfd42507c0301bd701bf301bdb08c06146207089a,0x458e33f92e39904c06fbc9707ba30cbdefac325692b708a0], by decide +kernel⟩
def L2a_aux215 : {s : List ℕ // s.all L2a_aux206 = true} :=
  ⟨[0x24ea2e330ee32cc4ed6e444bd3b37cb7743a2714523708a2,0x3a70dc732bbcb073d4e641d10402eec62fdc325a303708c2,0x392fcc8f0bc2f11bf2fcbc2ffc28f83e10441054603708ca,0x38d0444d1344105c2efcbcf02be6f3bff08c2224503708e6,0x43afcbbd0ec3b03bfd0cbd903c06fd42af4406246a449488,0x47f3dbe2fbbef6ba8b0ec8320c38f63d908421162244948a,0x40f0fba2e8c330bb6f02c6b1ac3d0641909424562204949a,0x4010040100400fe40501405013f901405014040621009552,0x40cf44250c4311bc1afab5b03bff0ebb70eb865a6226188a,0x43b02bd5013daff41afabeb06bd0fd424fd4242632861890,0x42ef3bfef3c6afec36f5bcb0dbe50b3f10b48c5632061892,0x400f43e90641908c110439304415023eb0e3c0246206189a], by decide +kernel⟩
def L2a_aux216 : {s : List ℕ // s.all L2a_aux206 = true} :=
  ⟨[0x46300c02fdba2e7c46f9be711ba0fa448fa44856128618b0,0x3f6fdbf705414fcbf8fe41705c18fd3f4fd3f426203328ca,0x466feb8efec1f15c330cbc6ebc28e6405013f8562e4d4408,0x43ed9c02f1c6312424fa418e53ff0ebdaf9bce5a2c454448,0x4c4ec4292238108bfef3b9f35cfb05bcee7b6e56aa454488,0x438ff39d173fd15bd300bd2e8c4afdc26e5c2658e84544c8,0x439023911a33111b8708b8720b9b0dc12f5c125a72854890,0x450d6ce091ce0eacacc9c6aec47eefbbf453345a32054892,0x40cfd43cf13c4fcbe0f6c1108c0f03bcd03bfc26b08548d0,0x460fd395153f51abb705bb6edc3f06c1aeec1a522a445488,0x469263010e36119ba710ba710baae1c82f9c225472845890], by decide +kernel⟩
def L2a_aux217 := (((L2a_aux207.val ++ L2a_aux208.val) ++ (L2a_aux209.val ++ (L2a_aux210.val ++ L2a_aux211.val))) ++ ((L2a_aux212.val ++ L2a_aux213.val) ++ (L2a_aux214.val ++ (L2a_aux215.val ++ L2a_aux216.val))))
theorem L2a_aux218 : L2a_aux217.all L2a_aux206 = true := (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux207.property L2a_aux208.property) (L2a_aux17 L2a_aux209.property (L2a_aux17 L2a_aux210.property L2a_aux211.property))) (L2a_aux17 (L2a_aux17 L2a_aux212.property L2a_aux213.property) (L2a_aux17 L2a_aux214.property (L2a_aux17 L2a_aux215.property L2a_aux216.property))))

def L2a_aux219 := L2a_aux41 45 2093 0 17 0x3164ef06b7835ab665e26ef5338000400020001000080004000200010000800040002000100009af8bc55de2aefb4778debe976000100008000400020001000080004000200010000800040001e3c7546b8029adfb6023f0053800040002000100008000400020001000080004000200010000800040002000100008000400024b072d3075533ae35d71aeb8d78f1c014ea8d6b7ed808fc014e0001000080004000200010000800040002000100008000400024b06eaa696983ae35d71aeb8d7921bb5eddaf74e417921bc90dfd67024f8127bfd25fd66feb38000400020001000080004000216470b238591b1e1617df0b237f66409a204d0fecc7f663fb32b24700438021c7cb587f6c32f 6 20
def L2a_aux220 : {s : List ℕ // s.all L2a_aux219 = true} :=
  ⟨[0x1e5a05b5a4de5a064cbd64cbd5fb141fb141c7e421b78205011d196e01925fffa5ed5263df84523fff8003,0x2455fdc10ee1b7ae1b7ae3f32e23a19c7db248901fffea03361e31d5f875e22dbde31d63b56c545fff8007,0x2619308a452450a2450a2450a1a3895a6f2608815efc8e95bd5d446dd446e04e2dec2a6921ed7237ff8013,0x201c49de6c9ff3e1ff3e21f8e9f967df967deac8a04962173b1da9e5fdf65fc87a16a021bc981617ff8017,0x1e8f11ec9f2094da0e12a09c29efc6df374e289b5fbff5fa29e064d6064d5fb0ee16f0e2e474120fff802f,0x1f52f1f2dd20597e16b5607e31fad9dfb901fe1220c032055edfd2e9fc78601741fc84207b380207ff803f,0x20a4920a4920a4920a4920a4920fda5f1391ec1dde2c9e49fb1e505a03a6e13e720a93213d44283bff80c3,0x1f0715f0715ef8a5f480e4b88613cce0d481cd6361c5b62fe39f6939fd185f4d1a3fdca17a0c321bff80c7,0x1f84fdf84fe0eb660eb660eb65ee2b1ee2b20979e018060b56e0247a02479f21ddfdd5e1f7342233ff80d3,0x1e73cde73ce0535610e2e33346031d6031d5de19e2ae4616badeb709eb709f590a3982201e701213ff80d7,0x20b93e10cc6380f20ae6a0ae69fbcb1f472201111fa84212b89f910600695fe565f7c960ffdc220bff80ef,0x1fd7edf1bf5ffff61e5061eb65f0fc205679fbd1a139f9fbc51f0246104f5ecbce1147e193e41603ff80ff], by decide +kernel⟩
def L2a_aux221 : {s : List ℕ // s.all L2a_aux219 = true} :=
  ⟨[0x15c84d5c84e464b2464b27415a1236212361bc74dd6b666bafe12a4e12a4de4115ff33de4ccc563cff8103,0x1328662b9ce2725e28e7e28e7dd2b11ee60a04599df09a51381fd87de7bedfbf5dd6a5e4a964b21cff8107,0x1f8729f872a0607a08372086a201719f830601c8a01de200cde04b51fb73df93ce070ce05fc80834ff8113,0x1b261d9d096585c5ff7de593d5d1a69d1a6a188fa05e7a24e39fd57612afda2cede9e6665ecc5214ff8117,0x1fe179fe179fefea01612131d9fd251fd251ff86dfea7e07df5efa8defa8e0287a1078a0b058020cff812f,0x1bdf31bdf32545c22067a20679dc6addc6ae157c202d421895a02b1602b15deb81fd88a3edc05204ff813f,0x1e1fd1e1fd21e0321e0321e032138d6138d5e0485e895e42015ccc15ccc161c6b624b8dfb3545638ff81c3,0x1e9da9f38e9c5ada38a0a38a0a0303e0303dde21626d1e16a15e8ec5df3863510dfe506141ac1458ff81c7,0x1d7621fab420dd42245a2245a20775e0775dd85da1f1da25491f6f2dd3a0e0a27203ef2189c81630ff81d3,0x1f6719f6719f6a7a129c213681fac35fac35f41c203d6a1de51f181df181e06391fa95214a383210ff81d7,0x1fb0920bab9f92260d99e0b71dfd89208be9f648e0556e09d6df6f09f183a01b4e10c2e033e40208ff81ef,0x1faa49faa49fb8ba09b6a09e99f98d9fb0560556e07d6601321fc745fafc9fccc20abd20418c0200ff81ff], by decide +kernel⟩
def L2a_aux222 : {s : List ℕ // s.all L2a_aux219 = true} :=
  ⟨[0x1835e22d9e28cae21ee3220151f2df5ee3fe227ddf3a3e299ae0f3f5f12ee093addb92e1189c521f7f8207,0x1e728a0bbea0ca5a0ca5a0ca59f8b620fb5a01381f9cf202cda0b06df5a9dfe2bdf6c2dffc1402177f8217,0x1f33c220e061a24e24766250f5f12120c93e02f89fc59a02e5de991a0f55dea0b20810605a7c261b7f82c7,0x1f172e10766124461244612445f53021e7c1fb001f396204ac1f7fc5f3495fdcc61565e0778412137f82d7,0x1ffebe01465ff0adffebdffebde9e35f74aa02b79f00fa294c59790a084d611f85ff506396e0521c7f8307,0x13ec561e55e2767e2929e2929dd1135f5e020eb8ddd6be48919f2e69f3f9e094e9d801a44e94b2147f8317,0x1f573e0d52dfa98e164561645607bc5fe565e6ce61063612855e16f1fd1ba09cb217fe9f59e014587f83c7,0x1fdb1208d6207bda07bda07bda0534212175ef4adf63b614c19f2c6de8aaa0c672094b20254406107f83d7,0x1bc3e1bc3e246471fd151fde1206fa606fa6134b5feeae21c05fad1dfad1e49acdf81165821c320f7f862f,0x1cb395b36c68ed6e395263a515e08d5ec73e2cc9e177fe2c6f5eab3df69a636f05a04363695c42077f863f,0x2036520365229cc20533205991fee5dfee5e01bc9fa52a0d0e1fb57dfb57e04211fcb720bc18120b7f86ef,0x20287e0287e15bb6036ee03a1e00521fe452012d1fd78205e99fbf79fe04a00ec9fd37a05a9002037f86ff], by decide +kernel⟩
def L2a_aux223 : {s : List ℕ // s.all L2a_aux219 = true} :=
  ⟨[0x1e2e61eeec22489200d1224892029ee0ea4e28c9e02a861764dd8855d8856353461149e23cf4320c7f872f,0x1f16fdf16fdff3c6124161b7bdeae85eae8602b0e0f32e1361df9729f9729fe3620dcea0ee7012047f873f,0x1eb451eb4520c16a14eb21551205f6205f61e96360b0361abd5e48f9e48fa089060ae1e1a9bc12087f87ef,0x6298e52ae652ae652ae652ae584d314f829b11196671a703521e124634d64eae6040e70dd1d72379f8813,0x2010a9d6fea24d7a010aa010a9f9cddfe6b1fd51df719e13751daf260061208826024a6156b012179f8817,0x1ef2adef2ae151860430e0430dfd815fd815ff435fc27608065fe395fe395fffb5fcdf608be402079f883f,0x1f9a0df9a0dfb6ee1a725fb6edf8c75f8c7600e89fab0a0f5b1e3629e362a1577e044f618f9c12339f88d3,0x1fc491fc492042d9fd30208e09f9b55f9b560067e0618e0a975fd559fd559fd0aa02bba073a002139f88d7,0x1f3aadf3aae3daa5f3aadf3aadf4c15ebdea0503df893e24df1c3291cc0be150ea089ea34e9c32349f8913,0x99e898cc1a7504276c6276c61d7a41e1a6e094c9e3fca686de91329a69a5a924983d4a0a07cb2149f8917,0x1ef2adef2ae151860430e0430dfddd5fddd5ff9f5fc83608625fddd5fddd5ff9f5fc8360862402049f893f,0x1fecc1fecc2009a2009a2009a1f2a95f2a9603225fd2fe16f65f2a95f2a9603225fd2fe16f6412309f89d3], by decide +kernel⟩
def L2a_aux224 : {s : List ℕ // s.all L2a_aux219 = true} :=
  ⟨[0x1fbea9fbea9fd6da0682a06829f6b89fec65fe0ae009ce11dc1f2801fa8de02515fc1960da3812109f89d7,0x1e93c9eba0a2df7a09c4a0a2a9f6845fd96e0534df8b660ab35f609df87b6186d5f78de098ac12171f8a17,0x201c9a01c9a087aa087aa087a9f5baa0cf3e03ccdf428600459fc5cdfc96a0a6f20094a06e7c02131f8ad7,0x1526c58516e49ffe495de4bc1db2cc1cc689e3e49bc30a31081fd86de6dcdfbf4dd6a4e4b7c4b2141f8b17,0x1f9af5fae1607b5a0a1820fe7609ca602ad5ec94df185213991e76bded56e06f3609a6a0dbfc02101f8bd7,0x1e5469e546a3385a0f52a0fb89fdae5fdae60a7d5e967e12b85f2d5df2d5e197ee014e607dfc16071f8e3f,0x20099200991ff671ff672009921adadffdae1918e053ee3b35dff385ff0fdfc6cde973e1f6ac523bf790c3,0x271a7e71a7e9cf7ea636eafc6dc46ada958dfd3f5838af14335c6099e11b9f7d618529b15d22f21bf790c7,0x20030e003e5ffcadffcae0030e0232e022c2061cdff7ee117e1fd731fd79e01121fabf20cbe41233f790d3,0x22b8fa00861ffd8dffd8dffd8df9b59fa022150460bb0617aee059aa05e71f570dec1ce2393c2213f790d7,0x20039e0039dffc65ffc65ffc65f2f3dea92e096de157f5f9dbe1097a157d9fdaaa06f8224c68160bf790ef,0x20e36a156e9e037a0dd0a0e369f5309f4f01f8a06201c6043fdfc6f9fcb020007dfa35e0bf241238f791c3], by decide +kernel⟩
def L2a_aux225 : {s : List ℕ // s.all L2a_aux219 = true} :=
  ⟨[0x21c56a1d229c6a221c56a1c569def75ec481f40ea3cbd20f60e03935f70e9fd581f0e82194043218f791c7,0x21e951dc0b1d35922f5722f571f31a5feee1d69fa2e36231fce07525d09c207c6a03f521409c3230f791d3,0x20f165f10bdf126e0ea2e0f08df18d9ff9b5f51fe0c7ee17d6201cb5f132a02b61fce420a0941210f791d7,0x209a5609a55f641e09a5609a55fb231fb231fce520d07202c79fb231fb231fce520d07202c780208f791ef,0x24025e585ee3d70e55fae585edfae72796e1cd139b297a4a809abc16215a6121cdebd9e1393cb61b7792c7,0x21454a18d7a17f0a17f0a17f09ec4163814df59fde90d60b395faaf5f80de040ddf77b619a7432137792d7,0x21d0ca1d78a1be0a1be0a1d0c9e1dd5f3c2602b95f24ae3137600045ee8b5fbb45ec71e2b5e472187793c7,0x205cba1b2420580a05cba05cba078e607765fdeddf7b5e124cdf2215f294e03255fced617cf412107793d7,0x1fd045fd0460f1ddfcd15fd04604682040fa066aa02b5a0bb41fe7f1fed7a01329fd7da067c0020b7796ef,0x1ee011ee01208ef208f6a09299fe5a9fe5aa0e9c5f13ee18cbdfe89dfe89e0625a02cf21055002339798d3,0x1deba5d489e28375d416628375c9e35e87f61d6e6173661d61e2d2d218c19c13920f2222c8a818139798d7,0x1fe32dfe32dfd745fdbf5fdbf5efc1defc1e104560a0d624a45e7d61e7d61f8da1f2a221cb8812309799d3], by decide +kernel⟩
def L2a_aux226 : {s : List ℕ // s.all L2a_aux219 = true} :=
  ⟨[0x1c39a5bd50e1fc561fc561fc55e5b9df9db204a49f1fca8aaadd80b9e5e35f031ddd89e192d852109799d7,0x1b1629faa3a8c29a0ed1a8c2995232e03a4e50c3dcdf464640dff29e486adec27e394b65efccb213179ad7,0x1f5969fa5b9f5231f9e8224271e1c2de24620e97607f961bad1fe715f969a033f5f82760e1c81210179bd7,0x1ea3120c7e2071020c0820c081f72de0420dff97df9af60b5cdf46be18bcdfb3edf55660703c123deba003,0x1f1a51f52f20a4720ea020ea0204e5e0494dff3cdf904dff305df3fe10d4df901df2c9e10984161deba007,0x1f76fa18b61f040a078f9f07b1e7215fe7061164e04a56084d60c549e6c2a14d6a08172166c0022deba00b,0x20282600971fc699fefd9fefd9f78aa0454601a85fe8c601a21f0d89fcb0e02c99ffada0e94c0635eba013,0x1fab41f9cd204592061fa06529f931a02e9601c71feab201f3df6ffe05ea1fb55df839e06ee00615eba017,0x1f617600a020a009fe5e9fe5e9f6ba1facae028b9ff6fa08aa5fe141ef7aa02855ff696100440225eba01b,0x202d0a06369f01e2071da071d9fc6b60eb7dfbed5faf7e01cfdfc2f9fc2fa00649ff6f2064700239eba0c3,0x202586124a9eb58e1210e02585f150a0dd2e00f11fdd5200eadfc5720a19200261fd0a20bf140819eba0c7,0x20759e06aca0cc3e4525a06ac9d2891aaf021cd82138423b669e77a60f135e6c95dd7565db9c2229eba0cb], by decide +kernel⟩
def L2a_aux227 : {s : List ℕ // s.all L2a_aux219 = true} :=
  ⟨[0x1fc729fc729ddc7a1d4420bc69eba121dabdfcee9f884a03dbdf68b9e919dfe29a0577a0ec641231eba0d3,0x1f14fa25129c44ca1f7ea204a9e0b4629e65fbb7606c4df6465feae5feae5f1bb5fcc8e264043211eba0d7,0x1f94c5f94c5e35c60e1f620b49e8b9204dc20eb120ebda0eaae08e01ecbd1fa629f76f21ce480821eba0db,0x203cce03ffdeccd603cce03ccdf6c0e09735faf5df7d9e00d86019adf6476083ce0190e0a8f4023ceba103,0x23efd66aa44ecd3e67ef600cdd50cedeafc5ea6c5c5646310a572f323e8d23dfd218f52849b0b21ceba107,0x1efd09ffdb99f0fa01d2e026bdd7a35f04a9fa7edf12ae13ae9f93c1d089e2bc12040f635e04222ceba10b,0x1f5e61dc1c9bfaba3b9d23ccf24d405df64ddda2dcafaddd7d5689ae3fe0dfa29e2e6ae40ed45634eba113,0x1f9a55f5cedec53e13f2e16a05e6c75fff4dffb5df97ddfa905f9a3a0d749f088a0c64a0f7f81614eba117,0x1a10fdf800e5c62e0384603845cf7e9cf7ea1667a03bfa22bba10d15b9e05faafde807e640e45224eba11b,0x1fd6d9fd6d9e75520dd65fe549ffa55fe5860033dfd8b606165f23cdf389e04e72023ea0ac980238eba1c3,0x21050a105759d5320f58610509f98f5f981e024bdf2bfe1fb85f5b1df5c61fe901ef0421bfc84218eba1c7,0x1f3d3608075dbd6614a4e09d55dccddfc08e06de616a8606d1e0dfe1eec31f62b1eff322d3281828eba1cb], by decide +kernel⟩
def L2a_aux228 : {s : List ℕ // s.all L2a_aux219 = true} :=
  ⟨[0x20314207611d8fc206fb206fb1fc2a600dd5ffe15fb9ce0ba65fc4b5f798600025fbbde0bc741230eba1d3,0x203cd603cd5ecd9e03d9603d9600461ffd41ffc81fcb2205aa9fb991ffda1ffce1fcb8205b080210eba1d7,0x1f300e420159702e464cdf300db2f61fd7be0dbe6014e62d99a059e5bb18a0cfe2008e22cd943220eba1db,0x1e8f9a0c4ba05f4a0db3a0e199f4396190fdfc7adf429e0626df897e05056007c5f82b60a284121d6ba207,0x1c97462087e0d82e285ee2990dcc9ba1e6f20d351f442207f69eb4fe402adee0add178e29b2456156ba217,0x1f88760e8c5f65ae0d5a60d5a5f1952063b20650203341f953200c92156f1efc52017c20887002196ba2c7,0x21083216ce1e66b2146a2146a1f5b661f025f96d5f528e05325f55061e9c5f9075f4c2e04cc412116ba2d7,0x1f01b218d89c7b92177e21e429f6ba5dc535f4f85e250617ae5c08b63f4560160e136862adb4521c6ba307,0x1e5dce1492dda9561747e2031609e35eb42209025dcd2e08ef9db06e2bd1a0cdf6047560ccc828146ba317,0x1f22da5e6f9bc2aa175ca1828a0bebe0fc55e91f5eface2a7dddb98e3aa460c7561302dfa2ac36186ba3c7,0x24dbe5730f6403564035640355cf045c87a6c13fdce3620a079e1aea45d61f93b1e0e061cb1c522d6ba40b,0x1fbb160248e10846002fe002fdf708df678e02925ff7660cc1df82b5f8bb60444dfd9160e74402256ba41b], by decide +kernel⟩
def L2a_aux229 : {s : List ℕ // s.all L2a_aux219 = true} :=
  ⟨[0x1f4bae1d185eb54e158c5f4bade26220c99a14379f99421762a07825dd4ae26c360c1fe124b414696ba4cb,0x206cf606cf5ee9de1ba2606cf5ff6c6009e5f0eeded39e31d55e4a9de377e0ce36092e615e0c02216ba4db,0x20660e04585dcbae082ee082edf1e1df4235fa4bdf860e0610e276e1deff2046420279210290122c6ba50b,0x20022205fb20370202d7203701e12b1e12b20df51f15d22c839df62df2d560cc5e02d8e2b54422246ba51b,0x214889ea6f1e857a1415216569f6dbe08505f1f8debc0e2edddf47fde30b5fe8f6243ee00c4416286ba5cb,0x206f39e197a0300a068da06f39e7cb5fcd460873a023ba08cd1e70be0346df7779f13fa0ea8016358ba813,0x1f493e0da05feb85fee56001758f40dda5b1fe959ebeda2eba5fd8b19964615eee0346e4613852258ba81b,0x20f6da02e39d898a067fa074b9b67461f1d6140a5fb89e263f5e7b45e7b4609bc5f207e1cbd432318ba8d3,0x206f39e197a0300a068da06f39eaa2dffabe0707e00cfe07615e4346006f5f8e35f2ab61013c18348ba913,0x20d28a0d289b06920b9b214d59b2181ec0e20087df417e1811dec549b25ea00ce5f45e61858432248ba91b,0x271ae9a21597c29a255ba255b99c1a6320e5f3a75f9fae60c25a2c85c4d060277608cadf384472308ba9d3,0x1f45960d65dffdcdfeaadffdcd8f8edd9f99fee39ec3ba2ecddfd7799a00615db60333645c5852250bac1b], by decide +kernel⟩
def L2a_aux230 : {s : List ℕ // s.all L2a_aux219 = true} :=
  ⟨[0x2091f60cb25f21fe08ec6091f5f478a157adfe305fb145fe5d20253a08095fc1fdf903e07b800639e3b0c3,0x214a0a14a09e6a1a143aa14a09e7cb630e85fb2d5f4f55fb86e036ae0ee3df710df0d8e0e4141619e3b0c7,0x225fce30215a4c9f1dbbe2ec6db5a125c061cb329b88aa0e9621e9257d80e1aa2610c461ddcc5829e3b0cb,0x1f911a05f895534a893ea0d30969bd68f7e5f92a5ea59e283e60ac6577696151f6064ee443347231e3b0d3,0x230f1a3105cd7f922e08e30f19e1c09e1fd5fc5b5cdb7654a0dec029ebda206381d79425e7d8e238e3b1c3,0x204f6a09511daec208eb208eb1f8c360908dfc7a5f83ca083f5fdc25f90f601795fd3ba0d3e41218e3b1c7,0x20696e0696d7c99e690b60696df566e1bf362bb7e0367e15ea603861dcf99f7f51e54d23eb885628e3b1cb,0x1d484a52a894a87a51769d4849dcf1dfe2ae2cc461a1c62c9edcfe95aeb061352e00aae5a1645630e3b1d3,0x2062a60bdc5f3aae0a7760aaa5f8a720f739fca91fbcd2028b9fc9a20ee69fc1c1fb40201fe8021963b2c7,0x218a0a00a21f388200a2200a21fb17a081820366a004aa0d7ca0431df6fe5ff66dfc4ae097cc022963b4cb,0x1e46520edb9f39e2043c210a99fd2ee165c5f64f5fc1ee1987600e1dec766004bdf9ade003f4183183b8d3,0x25d045b9e4562b5e1c58e1c58d9343e3439a35eb20b70287bf5de6399341df1fddc782de6c78523083b9d3], by decide +kernel⟩
def L2a_aux231 : {s : List ℕ // s.all L2a_aux219 = true} :=
  ⟨[0x1f3695f3695f50be0c0b60c0b6120fde63d5faf85f7dc60527de56c6113edfc6bdf94fe12d44023ce9e103,0x1d677dd677dfa946282d62893603045ee98df2755ec3d5e9345fc4ea10ba1ebd620faa20ca101634e9e113,0x1eae69eae69e5bea148ca13bd9ece25ece260c2361a56df7ab5fe01dfe01de6fddf531612ffc1478e9e1c3,0x1ea7f9ea7f9e68ca1425a148b9e45ede45edfeb9e17225f3a7e06ec606ec5f3995f8cce163541630e9e1d3,0x1fa79de6c6df77b60cf4e0d27e0a851ef3ddfd705fa545fd9d1ebdaa14e0df8d75f5bb6046f8063489e913,0x209cb609cb5c4cce0932609cb5fadddfadde0023df6cfe11cb5fb18dfb18e005edf70ae120642238e1f1c3], by decide +kernel⟩
def L2a_aux232 := (((L2a_aux220.val ++ (L2a_aux221.val ++ L2a_aux222.val)) ++ (L2a_aux223.val ++ (L2a_aux224.val ++ L2a_aux225.val))) ++ ((L2a_aux226.val ++ (L2a_aux227.val ++ L2a_aux228.val)) ++ (L2a_aux229.val ++ (L2a_aux230.val ++ L2a_aux231.val))))
theorem L2a_aux233 : L2a_aux232.all L2a_aux219 = true := (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux220.property (L2a_aux17 L2a_aux221.property L2a_aux222.property)) (L2a_aux17 L2a_aux223.property (L2a_aux17 L2a_aux224.property L2a_aux225.property))) (L2a_aux17 (L2a_aux17 L2a_aux226.property (L2a_aux17 L2a_aux227.property L2a_aux228.property)) (L2a_aux17 L2a_aux229.property (L2a_aux17 L2a_aux230.property L2a_aux231.property))))

def L2a_aux234 := L2a_aux41 700 700 0 13 0x369afdc7ee3921c9086b80040020010008004002001000800400200100080040020010008004002001000800400200100080b405a02cfea7f53fa9de19458423f50ee700080040020010008004002001000800400200100080040020010008004001e293b078a3c51e29000778421328a7737ea4002001000800400200100080040020010008004001e28f149d83c51e290007923f513c7b955c84002001000800400200100080040020010008004001e489e37ea2e4372b00080040020010008004001bd6d5a6ad4632319449 7 19
def L2a_aux235 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x80483009060120c02418048301cd2039a4073480e6904ec9fb45bf68b7ed16fda2e17a48b63fff8000,0x80483009060120c0241804830243204864090c8121905629fa59bf4b37e966fd2ce1c408b61fff8001,0x80483009060120c0241804830243204864090c8121905629fa59bf4b37e966fd2ce1c408b60fff8003,0x8000100002000040000800010035a006b400d6801ad074d5ff953ff2a7fe54ffcaa10888561bff8005,0x8000100002000040000800010035a006b400d6801ad074d5ff953ff2a7fe54ffcaa10888560bff8007,0x813430268604d0c09a181343006b200d6401ac803590e9a9fa59bf4b37e966fd2ce1c408b60b7f800f,0x7e0c8ffb5dff6bbfed782880ffe0dfedc3ff837ff0700b9a00d33f3338034d0069a031a82852bf8015,0x7b4a303e4607c8c0f9181f22fb9b1f736423ac847590562a0101bccc3804070080e15988b607ff8023,0x7cb1ef8cc60c38c1871830e2fb361f79b4247684431062c9fc2cbf8597f0b2feade11f28b603ff8027,0x7cb1ef963e0b09c16138359efbcd9f79b42476848ed05951fafdbf5fb7f56efeade11f28b6037f802f,0x7dab8fb5720651c0ca381946fdb79fb6f400b68016d01e75fffbbfff77ffeefffddffa182a06bf8033,0x7a1aaf8c9e1005c200b85a9ef8b65f76dc014b8029707a1e01153e3d680455008aa09c107602bf8037], by decide +kernel⟩
def L2a_aux236 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x7dc28fb85204de409bc84b64fc691f8d23ff787fef105595f4553e8aa822d9045b20635856023f803f,0x7fe49000b200164002c8005900c5a020f403168083d05eb5fe5f3fcbe7f76cff2fa133685639ff8040,0x7fea2ffd45ffa8bff5185723018b2041e4062c810790bd69fc39bfa837f0e6fea0e10d08b629ff8042,0x7fe49000b200164002c800590100a02854040280a1506265fde93fbd27f594fef4a158485619ff8045,0x7fea100161ffa840058800b0ffe4a004d3ff9280135085e6000b400168002d0005a10fe85609ff8047,0x7ffa8fff51ffea3ffd4801b8ffe4a004d3ff928013507ad5ffc94009a7ff250026a0f5a856297f804a,0x81433030a6050cc0c2981852ffc92009a3ff248026910bc9fa59bf4b37e966fd2ce1c408b6097f804f,0x7de9ef94bdf7a7c0e5d875a6fbe21fb9c3f630835a504419f4c5bfb737f6e70041e118a85610bf8055,0x7f69cf87b1fda73ffda858a0fe415fcd6bf8a582f3700d85f598c07817da2f01e06089a856203f805a,0x7e5b8fcb72063a40d7c81af8fdac9fbdd41152824b506265fd653fbd27f7a4fef4a0edc85601ff8067,0x7cd32fa2a60decc1de983bd2fb591f7ba422a4849690c4c9fa59bf4b37e966fd2ce1c408b6017f806f,0x7c92efaa5e0217c233d8446af85c5f9183fefc81d07057c6012d3eb9b7f0cf01fba07ae05600bf8077], by decide +kernel⟩
def L2a_aux237 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x7a65cf4cba032f4447a884d4f7b2def65bf86382ee309935ef65bdecb7f0c705dc613268b6003f807f,0x84c9109921ee764315884c91083e5ef7fbddc784e46ff63e0a25bfbf17f7e2fefc5fdf88b61af78085,0x898c708525de4cc4c63899c32145ddbb0bb76188f5302fadfddf3fbbe7f77cffab2092e1780af78087,0x85330facd1f59a429987d66906a05fa0ebf41d84786f95962ae8bf2dd8415f082be10579182a77808a,0x7f8a0ff141fe283fc50824e10005a000b400168002d0246601cd4039a8073500e6a064e85622b78092,0x80938fa3d2024e4049c80938fea39fd473fa8e7f51d07ce6006b400d6801ad0035a0ffc85612b78095,0x7f1aeffe09fc44c17e281525016a9fd2f3fa5e818cf00f7dfe0dbfb107f62103466024882602f780a7,0x82360f84b208d84187c82360f5b15f936c089f8180b0662dedbfbfdf38284b05e2e12888b602b780b7,0x8474508e89ed2342eb28474501afdf4b0bea998657afe5161895bf2fd7e5fafcbf601708b618f780c5,0x8032100641ce704314885a5105f2de788bcf118ecbb012964212c03c78078f06b2e1cad97608f780c7,0x87c9afdc06060cc26d781f5f0d05df953bf2a781acaf9a3e05d73fdaa7fb54ff6a9fed50b8287780ca,0x7fd06ff185ff41c07bb7fd0700355ffbec00d58069f00dedfeb23fe2e7fc5d002a203b501630b780d0], by decide +kernel⟩
def L2a_aux238 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x7edd8f6f51fb7642ecc821390101a02033e5d683b6d0883defa34098e8131d0263a1a9791620b780d2,0x7fdf0ffbe1ff7c4021080420ff079ff173fc1e7fc5d1aa8e0065402da805b5017ca2f5b91610b780d5,0x7b67cfd7a9ed034576a8445502a2df8eebf1dd87403094de0253bebf97d7f30d07602538b600f780e7,0x7bd0cf7a1a0785415d681e1500425f50ec01578097b0c035f33ac06d983c27085e6089a8b600b780f7,0x8006b000d5f297c0fad80abafe73df48cc041f8128f02e4dfb423ebbc82314fda120f970560cfb8103,0x7f6dafedb5fdb6bfb6d82dbeffa65ffb5bfe997fd3303d9e081c3c8ec82071040e2081c0b82c7b810a,0x80760fb64201d8403b080760ffc51ff8a3ff147fe29058b5fe9e3fd3c7fa78ff4f20cee8560c7b810b,0x7fc8afef9dff22bfe4580bbaff5d1feba3fd747fae8ff5d1e654c04478088f0111e05ce85624bb8112,0x7e91cf9a89fe613fcc2846f4ffbd5ff7abfef57fdeaffbd5f450c0449808930112602db858243b811a,0x7f2e4ff019fe03415417fa76fc60e00014000281aa5029f1fc9e3f93c8058700fe206c882604fb8123,0x7fb30e046208204509082080fc0b9f8173f02e820ad12c0df90940f2281e450bd2a0e97916047b812b,0x7f1eafe3d5fc7ac063982be6feffdf9a8400a081be10103df79ebf7ec80cef019ae049d828043b813b], by decide +kernel⟩
def L2a_aux239 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x7e04101cfdf81040a0380e7effb99fc74bfee682010ffb99ffec3ffd87ffb0fe76e02ea82618fb8145,0x28e894b160a3a25c678aa4a0ca355816eb02dde0b8328b6dd97dbb2fb765f6eab4ea97cfd608fb8147,0x7ffa8fff51ff66400dc801b8ff249fe493fb8a7fb35096f601cd4039a8073500e6a0bd6856287b814a,0x811d702a8e0449c0b53816a70076200ec400d0807210f789f9eebf4e57e7bafcf761dd38b6087b814f,0x498930c7be1981c5fc78c2bf04265e125bc35f7e046fc08df3173e62e7cc5cf98b9f3172f630bb8150,0x800f4ff5f1ff514007a803410006dfe8ebfdb3800370006df670c02c18046300b06016081620bb8152,0x7ba76f7dedf2fcc07298e05f03419ded53f56c82d3907109bc9ac3e4581a0303406119f916203b815a,0x7e038fbec202ca4229280fe4fe605fdefbfbdf82cff03fc9fcb2bfc2f7f85effa36082105600fb8167,0x77a54ef4a9de9554e2e77a55481d60b41b19c9b13cec67261629c2c53571df257161629cd878f381c0,0x7fff4fe639fffd411a98093d021adfde7bfbcf815fefef3dffc9bff937ff2701d79ffc982468f381c2,0x7fb2eff65dfecbc240780a4701925f8efbf1df83c32ff65e047f408fe7c8a1023fa0a5b05618f381c5,0x7ffbcfff79f35942e768158901741fb1a3f63484b9100e65ff843ff087fe10ffc22063685608f381c7], by decide +kernel⟩
def L2a_aux240 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x808ecf6f79edef4799a7dcad08315f070bded1869b709036196cba9a5865b31659e196c976287381ca,0x85971056d1f1ae436908570109d6dec1abd835840b300fc60458bfc4b7f896ff12e03118b8087381cf,0x792dae60bde4b6d1055792db023ee047dc08fb8870312095a93a3f3127e6250b662535f35630b381d0,0x79fdeedcbde7f7c9d5187767057360ae6bb42f82caf0616db5c2438aa871550e2aa1dba23620b381d2,0x7d08ce4c21f4234b74088348f82a5f054be0a98740f10d55eed9bddb37bb670dc464f3f97610b381d5,0x7f44900951fcf840ed680bed00785feb53fd6a812e1007860031bfca07f9410229a008b81600f381e7,0x7cd030ca260960c12c182582fe50e1648c0e0d7f286fe50df9fe4274a8118cfcff1f9fe0b619378245,0x81d1f0b7ae1659be3b7859c6f906e0194c2d477ca4700ca5f781436c07dc54fbc0a07080b62937824a,0x8156502aca055940ab281564ffdedffbdbff7b7fef700a65ffbdbff7b7fef6ffdee014c8561a378285,0x801d9003b20076400ec7f6c90005a000b400168002d087f5ff7f3fefe7fdfcffbfa107285632378290,0x8000100002000040000800010005a000b400168002d087f5fff53ffea7ffd4fffaa10e885612378295,0x7cff2f9fe60e9cc1d3983a72fd2cdfa59bf4b37e9670e205f70a3ee14846a908d5218f10b6023782bf], by decide +kernel⟩
def L2a_aux241 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x8156502aca055940ab281564ffdedffbdbff7b7fef700a65ffbdbff7b7fef6ffdee014c856183782c5,0x81a97028b60516c0a2d8145affdedffbdbff7b7fef700a6600004000080001000020000056283782ca,0x801d9003b20076400ec7f6c8ffe4a004d3ff9280135087f5ff3d3ff827fcf4ffe0a1072856303782d0,0x7feccfffa9fff5400f27ffd4ffbf9ff7f3fefe7ff0508fadffc64011880231006720ffc856103782d5,0x7fe49000b20016400b080160ffdb1ff743fe647fed908d45fff240170801d9005c20fe6856203782da,0x7fe49000b200164002c800590005a000b400168002d07ce5ffdf3ffbe7ff7cffefa0ff48562c33830a,0x800010000200004000080000fd91200ec401d8803b1059be045a3fe287fc50ff8a2095f8560c33830b,0x78a730262e04c5c098b813170929dfb3abf6757eceb00616000040000800010000200000b834338310,0x7d1e901272024e4049c80938ff199fe333fc667f8cd06e25ff7f3fefe7fdfcffbfa11d48562433831a,0x804b4fcb7a01dd4025a804b4f355e0596c0b2d8355306fbdf313c051d82bf3014760b9f8760433833b,0x8000100002000040000800010227e044fc089f8113f0389e00004000080001000020000056383383c0,0x8c0dd181ba30374606e8c0dcff42dfe85bfd0b7fa1706045fdbfbfb7f7f6fefedfe0b42b56183383c5], by decide +kernel⟩
def L2a_aux242 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x7ffa8fff51ffea400dc7ffa8febd9fdff3fbfe7f7fd0a8b602174042e8085d014da0c62856283383ca,0x8c3f5187ea30fd461fa8c3f4fedfdfdbfbfb7f7f6ff05a15fdbfbfb7f7f6fefedfe0b42b56083383cf,0x800010000200004000080000ffe4a004d3ff9280135087f5ffb34006e7fecd001ba10e8856303383d0,0x800010000200004000080000ffe4a004d3ff9280135087f5ffb34006e7fecd001ba10e8856103383d5,0x7ffa8fff51ffea40058800b0ffea200163ffa88016108745ff7c40084800010021210d2856203383da,0x807a700f4e01e9c03d3807a6ffd51ffaa3ff547fea9057b9fe6cbfcd97f9b2ff36607e1836395f8440,0x818cb031960632c0c65818caff7f1fefe3fdfc7fbf911d49facfbf59f7eb3efd67e19f28b6195f8445,0x816f302de605bcc0b79816f2fff51ffea3ffd47ffa910e89fa59bf4b37e966fd2ce1c408b6095f844f,0x7d136fa04605c9c0b9381936fe281fc0b3fff07ffe0fffc200efc01df7e8fafd1f600ef858301f8450,0x7aab0f2aea06544020a89e64f1b75eff5c0967812cf0bcbdfa47bf48f7d3e2fd23e21e98b6101f8455,0x819ad02e79e25940b9e8173d03fbdee02bdc0584852fef362587c185d82e4b061760c2e8b8185784c5,0x8341cf8769fd23415467f48d0bcddf7d9befb3823fafbece110fc061782c0f075460b038ba285784ca], by decide +kernel⟩
def L2a_aux243 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x800010000200004000080000fe4e5fc9cbf9397f2730878e0a773c004829dd053ba0a770b63c5b8500,0x80760fb64201d8403b0807610032e0065c00cb8019704afe0065c00cb801970032e095f8561c5b8501,0x81ffeec01607ffc0fff81ffefe4e5fc9cbf9397f2730878e0363c06c780d8f01b1e03638b62c5b850a,0x804c8fd032013240264804c8ff6ca05813fdb27fb6504925fff53ffea7ffd4fffaa0a408560c5b850b,0x77b94fd469fceb3f51a8d224fedb5f04bbfb6d7f6db08e4e055ebbb138157b03de61bcf8b8241b851a,0x7ec0efd81dfb03bf81785f9affab1ff563fc9c7fd59105ca05a6c0b4d8169b02d3605a68b6385b8540,0x80059000b200164002c80058fffa9fff53ffea7ffd508745fff53ffea7ffd4fffaa10e8856185b8545,0x7ffa8fff51ffea400dc7ffa8fffa9fff53ffea7ffd50874600213ff3a800850010a1114856285b854a,0x80059000b200164002c80058fffa9fff53ffea7ffd508745fff53ffea7ffd4fffaa10e8856085b854f,0x67e7cf7a4a1c464388c87118fc495f892bf1257e24aff2d9f892bf1257e24afc495fe5b176301b8550,0x7f750feea1fdd43ff68824b0c2be607b7c225f844bf0e1fe0d73bde397c3f2f78e605b497a101b8555,0x7c6aaf91760029c0005871f300b25ebfbc01c18059305961fe7240c0e7f9c8ff8ea08e4856201b855a], by decide +kernel⟩
def L2a_aux244 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x809c4f721a027140ff2809c50b54e0806c100d8201b0403614abbeb117d6230d1b5f5888b8785385c0,0x82d1f03a75f93ec1dc783b8f01545f5cdbeb9b81f5b00b56081b3f69e7fbacff9c9ff39056185385c5,0x7f22efb055f703c52b17dc0efe13dfc27be42786953031360dce3dd5085ba506e720dce0b6285385ca,0x80acafe121f9874051780a2f03e7dfe323fc6481cdb03abe0278bfe857fd0affa16007d828085385cf,0x8156502aca055940ab281564ffdedffbdbff7b7fef700a65ffbdbff7b7fef6ffdee014c856181786c5,0x801d9003b20076400ec7f6c90005a000b400168002d087f5ff7f3fefe7fdfcffbfa1072856301786d0,0x8000100002000040000800010005a000b400168002d087f5fff53ffea7ffd4fffaa10e8856101786d5,0x8000100002000040000800010000200004000080001029de000040000800010000200000183c138700,0x7ed90fdb22170c3f6c87ed9100266004cc0099801330204e044fbd4e58113f0227e044f8b81c138701,0x802d8fe23200e24016c802d8ff44a02f93fd127fa25020ce00c14012a803050060a01e18162c13870a,0x800010000200004000080000fa7ea02d1405a280b4505b960083401068020d0041a09248560c13870b,0x4133b18f2e32c0c63cb8c7970075600eac01d5803ab007560000400008000100002000035634138710], by decide +kernel⟩
def L2a_aux245 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x78c2b0257e0a37c095f812beff8a2049c3fe287fc50ffcc212d1bf8797f0f2fe1e5fc3c8b694138711,0x7fe49000b200164002c80058ffbf9ff7f3fefe7fdfd08ea6006b400d6801ad0035a0ffc8562413871a,0x8000100002000040000800010000200004000080001029de00004000080001000020000018381387c0,0x8c23d1847a308f4611e8c23cfea8dfd51bfaa37f54706b45fe17bfc2f7f85eff0be098ab56181387c5,0x80938ffc51ff8a3ff147fe290005a000b400168002d087f6006b400d6801ad0035a0e9a856281387ca,0x800010000200004000080001175e62ebcc5d798baf31e1fdfdbfbfb7f7f6fefedfe0b42b56081387cf,0x801d9003b20076400ec7f6c90005a000b400168002d087f5ff7f3fefe7fdfcffbfa1072856301387d0,0x800010000200004000080000fda85fb50bf6a17ed430d39e04afc095f812bf0257e0773858101387d5,0x800010000200004000080000ffca9ff953ff2a7fe5508f56006b400d6801ad0035a0ffc856201387da,0x736d9017b2055440aa884b68ff3b5fe76bfced7f9daff3b5fc35bf86b7f0d6fe1adfc358b634998910,0x39a7f1c2363846c708d8e11b01a55ff57bfeaf7fd5effabe000040000800010000200003b618998945,0x7fddb0157dff76bfeed7fddb000020000400008000100001c9c0c15b382b67056ce0ad98b608998947], by decide +kernel⟩
def L2a_aux246 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x7eebcf51fa05b140b62816c4ff735fb98bfdcd7fb9aff735fe59bfcb37f966ff2cdfe5985630998950,0x80478fb8e2011e4023c80478ff2cdfe59bfcb37f966ff2cde4b9c06f380de701bce037985820998952,0x7f234fe469fc8d4227e7f234feb55fd6abd1717f5cf10ca61a96c352d86a5b0d4fd7b06af4789189c0,0x7f5b0feb61fd6c419c87f5b0fec95f44abfb258153b06d7e0501c0a03814070280de6f8914689189c2,0x7f6caff105fe20c0d138058b00352006a3fa508036101fcdf89ec02eb805d700f1e0497016189189c5,0x7c674fcac9f959451fe7e56503b0dededc0ec381d870e3b5cf9fc0e0381c070380e145a916089189c7,0x8f4526665e3d14c7c338f4530084e0145c0213804270084dffce400148002900052000a416309189d0,0x8dfa27431e37e8c6ff58dfa3006e200dc401b880371006e1ffcfc01557ff86fff0dffe1bb8209189d2,0x7f866f822dfe19c2ea97f866fd3b5fd0abfa157f42b08afdeba1409b88137103b82126e056109189d5,0x7fea0ffd4200b0401607fea0fd6edfaddbf3ab7e7570dde6057ac0af5815eb02bd605fe8b638198d40,0x7fea100162002c40058800b0ffefa00633ffbe7ff7d08695fff53ffea7ffd4fffaa10e885618198d45,0x816f302de605bcc0b79816f2fff51ffea3ffd47ffa910e89fa59bf4b37e966fd2ce1c408b608198d4f], by decide +kernel⟩
def L2a_aux247 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x67e7cf7a4a1c464388c87118fc495f892bf1257e24aff2d9f892bf1257e24afc495fe5b17630198d50,0x596b2ee3ee2f75c5eeb8bdd6f7881ef103de207bc40fa9420469bf5897eb12fd62600dca3610198d55,0x800010000200004000080001000020000400008000102d8e0000400008000100002000002638118fc0,0x8000100002000040000800010005a000b400168002d087f5fff53ffea7ffd4fffaa10e885618118fc5,0x816c702d8e05b1c0b63816c70000200004000080001000020000400008000100002000005608118fcf,0x7ffd4fffa9fff53ffea7bd0f0005a000b400168002d087f60000400008000100002000005630118fd0,0x800010000200004000080000fda85fb50bf6a17ed430d39e04afc095f812bf0257e077385810118fd5,0x80001000020000400008000100002000040000800010000205b1c0b63816c702d8e05b18561fe79001,0x816c702d8e05b1c0b63816c7000020000400008000100002000040000800010000200000560fe79003,0x8c3f5187ea30fd461fa8c3f4fedfdfdbfbfb7f7f6ff05a15fdbfbfb7f7f6fefedfe0b42b561be79005,0x8c3f5187ea30fd461fa8c3f4fedfdfdbfbfb7f7f6ff05a15fdbfbfb7f7f6fefedfe0b42b560be79007,0x816c702d8de388c0b63816c70000200004000080001000020000400008000100002000005616a79011], by decide +kernel⟩
def L2a_aux248 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x8c3f5187ea30fd461fa8c3f4fedfdfdbfbfb7f7f6ff05a15fdbfbfb7f7f6fefedfe0b42b5619e79045,0x8c3f5187ea30fd461fa8c3f4fedfdfdbfbfb7f7f6ff05a15fdbfbfb7f7f6fefedfe0b42b5609e79047,0x800010000200004000080000ffdedffbdbff7b7fef700a660516c0a2d8145b028b606a58562967904a,0x8208506a79e29e41ba68157507365fd3bbfa777f4eefe9ddfd67bfacf7f59f067d5fd678581ae79085,0x81f50fe771e3c240fa881f510983df6d2beda5844ab021be1872c02b38056705d7e0ebe8b60ae79087,0x80d70fef11faca410687f789018c5fe28bfc5181116ff14605cdc00a780fd7024c603f583a2a67908a,0x821270424dd690c109382126fe9f5fd3ec1d9f7f4fafe9f6000040000800010000200000ba32a79090,0x824e0fdb21fb643f6c8824e0fff65ffecbffd97ffb301b3e04afc00278004f0009e077385622a79092,0x800010000200004000080000fedfdfdbfbfb7f7f6ff05a162ebcc5d794233b175e63c3fb5612a79095,0x7f181035e1fc6040f887f1810752df582beb05868c2fd8561ce4c1c3b7227f070ee0e1d8b818e790c5,0x8950f00cede871c1b178320f0a009fade3f5bc8042d0421a11c1bf13d7e27aff2fe06038b608e790c7,0x810e4ff241fe484054e7f92100addffbabff757feeaffdd6048abfd15807f70114e01fd818286790ca], by decide +kernel⟩
def L2a_aux249 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x800a100141f158400508382101e1e03c3bda5d80f0f01e1e019cc03398132700ce6019c8ba20a790d2,0x8c3f5187e90b0f461fa8c3f4fedfdfdbfbfb7f7f6ff05a15fdbfbfb7f7f6fefedfe0b42b5610a790d5,0x8099d01e39f0e5404ce8107cfb4b605dbbf09d7e81b02ac60392beb5b80e4b0381603928762ce39102,0x80d2301a45ecd1c0c1980d22fcb460052bf7217f36b023d201c33f5b28049d0138a0a108560ce39103,0x800010000200004000080000dc9be9698b726f6e4df4244e4cf8a94ef933e3267c64cf8f762c63910a,0x800010000200004000080000ff6ca04fd3fdb27fb6504b3601273f2ee8049d0093a0bb48560c63910b,0x7dd1f00df601bec037d806fb0000200004000080001000020000400008000100002000001624a39112,0x8017cfe3c1f8f742f56807ad00cee019dc033b810c702f6e005ebf8ef7f1df06e35fc7785468e391c2,0x8696502ca9b82544f0a8165501e85fb21bf64380c4f0189e07f8bfe9381cef03a0e073b8b618e391c5,0x80f14fdfb9e2cb464ba81b75019e5ff55bfeab84ce3065d5fdb4bf39b7e73706d8607328b608e391c7,0x8129b0023df67ec1c378011f02e6201d33f95c8074d00e9a05bfbeff580c2b05eee030a856286391ca,0x7fe7100521f06c40da880ef10138e0271bd651809c703fcdfceabef858446efef95fe528b620a391d2], by decide +kernel⟩
def L2a_aux250 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x800010000200004000080000ffe8dffd1bffa37ff47006a20375c06eb7b67701bae047803610a391d5,0x7fb7905dca03c74078e80f1cff976098dc03d97fcbaff975f7dcc18a5812c6fe855fd0a85619279245,0x81ce30250e033fbf43480cfeffcf201ea3ff3c7fe78ffcf1fd22c0f54813b0fe015fd2282a2927924a,0x800010000200004000080000ffdedffbdbff7b7fef700a660516c0a2d8145b028b606a58561a279285,0x8000100002000040000800010005a000b400168002d087f5fff53ffea7ffd4fffaa10e885632279290,0x800010000200004000080000ffca9ff953ff2a7fe5508f56006b400d6801ad0035a0ffc85612279295,0x800010000200004000080000ffdedffbdbff7b7fef700a660516c0a2d8145b028b606a5856182792c5,0x81a97028b60516c0a2d8145affdedffbdbff7b7fef700a6600004000080001000020000056282792ca,0x7fe28ffc51ff8a3ff147fe28ffe4a004d3ff9280135087f600294015a800a50056a0e9a856302792d0,0x7fef900211ffbe400847fef8ffd59ffab3ff567fead08df600134012e8004d004ba0fe6856102792d5,0x7ffa8fff51ffea3ffd4801b8fffa9fff53fee2801e508535ff9d4014a800850010a104e856202792da,0x7fe49000b200164002c80058fff51ffea3ffd47ffa90292e000040000800010000200000183c239300], by decide +kernel⟩
def L2a_aux251 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x7e34100b820170402e0805c0f66a60705c0e0b81c170382e0ea3bfa257f44afe895fd128b45c239301,0x81c0b04056080abb1a78202afdbd1fb7a3f6f47ede9159a9fc7bbf8f77f1eefe3de11968b62c23930a,0x800010000200004000080000fcbba0153402a68054d05b9604fd3fe0a7fc14ff82a09248560c23930b,0x4ba991510629b3453668a6cd0064e005c40193803270064e000040000800010000200002c634239310,0x800010000200004000080000eac460849c10938212704a8e0dc7bfa7d7f4fafe9f5fd3e8ba14239311,0x7f319003b20076400ec801d8ff9f9ff3f3fe7e7fcfd0272e004b400968012cffafa05058162423931a,0x80001000020000400008000100162002c40058800b10271e00004000080001000020000016382393c0,0x8c0dd181ba30374606e8c0dcff42dfe85bfd0b7fa1706045fdbfbfb7f7f6fefedfe0b42b56182393c5,0x80330fff01ffb43ffc07ff80ffefa000b400168002d02d8e001540082800550020a04cf816282393ca,0x7ff80fff01ffb43ffc07ff80fffa9fff53ffea8008502d8dffff400ae800ad0015a04cf816302393d0,0x80059000b1ff924002c80058fd875fb50bf6a17ee4b0d39e0457c0a3b81267026de075d854502393d5,0x80059000b1ff924002c80059001f9ff1f3fe3e8030d08095ff274029e8032cffd5a0efa856202393da], by decide +kernel⟩
def L2a_aux252 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x800010000200004000080000ffdedffbdbff7b7fef700a660516c0a2d8145b028b606a585619479445,0x89fb10463203da4118c80cf9065a5fd75bfaeb7f5d6febae1dd3bfe9976a7affa6609a88b8184794c5,0x834e50051a00a3411b48151d0230dfd0bbfa1781dc2fe85e0c6bbf9bd7f6b6fed6dfdad858284794ca,0x8000100002000040000800010227e131cc089f8113f0227e0138bf3cb804e3009c601388b63c439500,0x8000100002000040000800010ecd6374dc3b358766b0ecd60e27b72758389f0713e0e27bb61c439501,0x800010000200004000080000dc9be9698b726f6e4df4244e4cf8a94ef933e3267c64cf8f762c43950a,0x8068f00d1df50ac08cf8068f0116a022d3d80e852110116a1312bf85f7f0befe17dfc2f854784395c0,0x852890a511f09042a3483e48fe615fcc2bf98583e8efea962171be7577ba6f00345fdef8b6184395c5,0x8b23cea3f1d47e4591e8b23d21bcdffedbabff7ffb7091c629e1badd37f5c720c6dfd71a38684395ca,0x8156502aca055940ab281564ffdedffbdbff7b7fef700a65ffbdbff7b7fef6ffdee014c856180796c5,0x7e072fe785fcf0bf9e185086f5af60343c068780d0f06cfdffcc3ff987ff310e42a05540b8100796d5,0x8000100002000040000800010000200004000080001029de000040000800010000200000183c039700], by decide +kernel⟩
def L2a_aux253 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x8159302b26066cbc80381593000b200164002c8005910fe9fa85bf2fb7ea16fd42e1c6c8b62c03970a,0x7cd52feae5fd5cbfab97f5730151e02a3c054780a8f0415e000040000800010000200000ba34039710,0x80f230268604d0bc6db81342ff7f1fefe3fdfc7fbf910729fc31bf8637f0c6fb54e18908b62403971a,0x8ba9b1d0ce2ea6c5d4d8ba9afea8dfd51bfaa37f54706b4600004000080001000020000356180397c5,0x8000100002000040000800010005a000b400168002d087f5fff53ffea7ffd4fffaa10e8856280397ca,0x800010000200004000080000f534e045ec08bd8117b042bdfba1bf7437ee870acb5ff9a856100397d5,0x80001000020000400008000100509ffb53ff6a7fed502ade004b400968012cffafa0505816200397da,0x7e93afd275fa4ebf49d7e93b000020000400008000100001fabcbf5797eaf2fd5e5fabc97634819910,0x800170002e0005c284379032fe0e5fc1cbf8397f07309b8dff3a3fe747fce901ef1ff3a114788199c0,0x8028303805e759c0f0981303002c9fecd3f8727fb3508465f9aebfe0d7f1caff8360376056188199c5,0x7f752feea5fdd4c05f97f7530115e022bbe4e3808af0270600004000080001000020000056308199d0,0x80d5aff835ea1bc06ad80d5afe4e5fc9cbf9397f2730878e000d4001a7da250006a041b056108199d5], by decide +kernel⟩
def L2a_aux254 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x8000100002000040000800010005a000b400168002d087f5fff53ffea7ffd4fffaa10e885618019fc5,0x800010000200004000080000ff10e03c83fc437f88701e4201dec03bd7f0e100ef601de81610019fd5,0x7ed16fda2e09753f68b825d50257df6804095f812bf03b9e000b400168002d0005a02cf0582feaa002,0x80001000020000400008000100609ffd53ffaa7ff550282e002b40056800acff9fa055b8162f6aa00a,0x7e444fe0b9fc173f82e84e350044dfcdbc011380227007f5ef3ac055180aa3015460623854662aa01a,0x7f99b0475dfe66bfccd7f5eb003b60272bedbb8058b03c8a00374006e7fc9d0091a055581619eaa045,0x812b10298204ac40958818e0fd159fc3b3f4567eccd1bd4e00214014a7fc650094a1dfb916296aa04a,0x817ef02fddd5fec1707817eeff7c5fef8c0a4b7fbe2ff7c5ffd43ffa87ff50ffea200dc0b61ceaa101,0x80938fa3d2024e4049c80938fffa9fff53ffea7ffd507c35fdbd3fb7a7f6f4fedea0d4e8562c6aa10a,0x7bf68f7ed1efda3dfb486b10fe93dfd27bfa4f7f49efe93df600bec017d802fb005f60097634aaa110,0x7c75ef8ebdf1d7be3af87144fe011fc023f8047f008fe011fc023f8047f008fe011fc0211624aaa112,0x7d338fa671f4ce3e99c85990fe775fceebf9dd7f3bafe775fceebf9dd7f3bafe775fcee8d6242aa11a], by decide +kernel⟩
def L2a_aux255 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x7f572feae5fd5cbfab9834c704b1e0aefb9bed8258f0577e00004000080001000020000118286aa14a,0x7cb98f9731f2e63e5cc8e509056860ad0b629782b430c5e60459c08b37869b022ce051997620aaa152,0x8009900131faf94004c80f6afff81fff03ffe07ffc10028200004000080001000020000008202aa15a,0x8054900a91fd9e3fa3480549069c1fb48bf03182400fd6e5f5ae40d2b81c66fad7203658581f4aa401,0x8037703375fa5cbf3b18037707139fc37bec7581c88fe991f800c06ae825b0fc00604518561b4aa405,0x80001000020000400008000100309ffbf3ffd6800d50282dffcb4002a80104ffcfa055b8162f4aa40a,0x7e5b70de05f901bf8637e5b7019de066bbc759817ff0ae3a0093401268024d0049a0fee856194aa445,0x800010000200004000080000fffa9fff53ffea7ffd507c36000b400168002d0005a0f9c856294aa44a,0x816c70296de40cc0b63816c7000020000400008000100002000040000800010000200000561c4aa501,0x8097efa116025fc04bf8097eff5f1febe3fd7c7faf906679fee2bfdc57fb8aff71605938362c4aa50a,0x7b6a8f6d51edaa3db54896d0ffabdff57bfeaf7fd5effabdf600bec017d802fb005f600976340aa510,0x8c3f5187e90b0f461fa8c3f4fedfdfdbfbfb7f7f6ff05a15fdbfbfb7f7f6fefedfe0b42b56184aa545], by decide +kernel⟩
def L2a_aux256 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x823af01b1de3fec06c7823aeff8a1ff143fe287fc51024e1fd88bfb1183156fec45fd888b8284aa54a,0x80001000020000400008000105d5dfdaabfb557f6aafed55d36cc116b822d7045ae09bd8b61988a845,0x7df00fbe01f7c03ef8084410ff7ddfefbbfdf77fbef002e1fac5bf58b7eb16fd62dfc260b63488a910,0x6c148d8291b052360a4a7d70f4a25e944bd2897a512f4a25e944bd2897a512f4a25e944e582488a912,0x80001000020000400008000102d8e05b1bc711816c702d8e000040000800010000200000561888a945,0x4e86f110162202c44058880afa5f5f4beb9df37d2fb00b7df2ae3e55c7cab8f9571f2ae2f83088a950,0x8063100c6201b83ee6d809b7000020000400008000100002000040000800010000200000162f08ac0a,0x7ebb30cb0dfaecbf5d97ebb3000020000400008000100001dd0ec1d478144f0289e05d99161908ac45,0x80cb101d82032c3f24880ec0ff499ff173fd267fa4d06406008140102802050040a03e28562908ac4a,0x806fafba3e01bec037d806fb000020000400008000100002000040000800010000200000162c08ad0a,0x7dc04fb809f7013ee027dc04fb005f600bec017d802fb005f600bec017d802fb005f6009763408ad10,0x8043100101fb10c004080e0efff01ffe03ffc07ff8100662000040000800010000200000182808ad4a], by decide +kernel⟩
def L2a_aux257 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x8000100002000040000800010060a00c14018280305020cdff3f3fe7e7fcfcff9fa07338162fe2b002,0x8000100002000040000800010060a00c14018280305020cdff3f3fe7e7fcfcff9fa07338162f62b00a,0x7fc7f03c95ff1fbfe3f7efbf007060410bfb618038301d260000400008000100002000005479e2b040,0x80203094ae0080c010180202ff5fe0447bed657faff0463e00c03f880803010060200c00b6a9e2b042,0x80f1509d4a03c54129a80f14fefbe18bebe26f7f7defefbdfe43c2bcd7f90eff21dfe438b619e2b045,0x8077b00ef601dec03bd8077b000020000400008000100002000040000800010000200000162962b04a,0x809d1013a1f6bb404e8809d101e260185bfaed80a32fe9e60254c002b800e7008e5fc068147ae2b080,0x80e9501d29fe99c074a80e95035c9fd18bfa3181394fe8c60275bfe857fd0b0050dff428282ae2b082,0x7eab707bd5faadc1ef57eab7021de083c40076810eefdb0a05f1413e37896309b71fd168581ae2b085,0x8bd4d05529d7394154a82a951d30df4bcbe979865aaf9da62195bb7e18027b004f6009e9782a62b08a,0x8321efebf5fd7ebfafd7f5fb00162002c40058800b10016208b5c116b751d3045ae08b58b632a2b090,0x800010000200004000080000fffcdfff9bfff37ffe7001060376c06ed7babf01bb603768363ce2b100], by decide +kernel⟩
def L2a_aux258 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x8012900252004a4019c7f8290000200004000080001000020593c0a1f798bb0287e050f8561ce2b101,0x7ebed02e55ecd340c9d8172afc5520271bf154809c70138e0293c020f7df110083e0c178562ce2b102,0x80afb015f5ef2fc078d80f1afc05df80bbf0177e02f13e3605364085c810b90217219490b62c62b10a,0x647bb099fe133fc267f84cfefa3d2024e4049c8093901271ff27bfe4f7fc9eff93dff279d634a2b110,0x7ef34fde69fbcd429fe7ef350d5260694b822d87fb70308603aabf50d7f67b0479dfd9e8b868e2b1c2,0x80bfcfebb9fd77418467f5dd10d460312b7b29871af014760582bedad7fddb02a1dff768b86862b1ca,0x7e8cf0e7f5fa33bf4677e8cefe2ae1254bf8ab7f156fe2adf37844d8c82d68f9bc1f3780b47f22b200,0x7c5a90bd2201d8403b080760f78be19e0c1fc37dedefbdbdf62cc2f2b7f4a303385fd288b61f22b201,0x76aa7471ee41f6bdd5b7bab6db10e3aa5c4e817dff6fbfedadb54d4867be450caa9ef913581b22b205,0x820090756a174d3861082218f68f61ae4c29c97d976fb2ee011cc023980473008e6011c8b62f22b20a,0x816c702d8e05b1bc711816c7000020000400008000100002000040000800010000200000563622b210,0x7bb9912fa21e743ddcc7bb98faf8621eec0c9f7d7c2faf85ef2bc4c7387462f795def2b9747922b240], by decide +kernel⟩
def L2a_aux259 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x638c93025267043f7347ee68e609e3408c344b8126ef848dc742c645786122ffe55eeb4af61922b245,0x8052d0d80a02d7402968073cfd0a6143fc00ad7ec72fd8e60314c386f8255af575603148b62922b24a,0x7d9f517c79f67d3ecfa7d9f5055ae0bd2c156b82ad7059fe0953c14e17410704a9e09539763a22b280,0x7efed0d5d9fbfb3f7f67dd7d018ee031dc063b80c77018ee083dc107b7a5f7041ee083d8961a22b285,0x8077b00ef601dec03bd8077b000020000400008000100002000040000800010000200000162a22b28a,0x7eeef0da55f88bbf7777e3df0005a000b400168002d087f60439c0ed3792ab021ce152d0563222b290,0x7b8fb0ffbdfc72bf8e57f1cb068ee0d1dc1a3b7a66306e16000040000800010000200001163c22b300,0x7bb7b0a7be01cec039d7dafaf1bc60991c28f58264704c8e0160402c07e48100b0201601761c22b301,0x7fe49000b200164002c80058fede9fdbd3fb7a7f6f50acd6022d4045a808b50116a0cba8562c22b30a,0x1e5572752e4dcac9b959372b00ac60158c02b18056300ac6000040000800010000200005363422b310,0x7fc19011b1ff06403647fc190255e07dbc0957807ff0261dfc4ebf89d7ef2afe275f91e85a3822b3c0,0x80990ffd01ff1c3ff407fe810005a000b400168023d085e5ffd1401b280155002aa0ec68562822b3ca], by decide +kernel⟩
def L2a_aux260 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x7e7cf0e175f96fbf3e77e76f0005a000b400168002d087f60601c0d0b78f1b0300e14490563022b3d0,0x7eefb0d37dfab6bf35d7eadb02a0e0a99c087380cc701b0e0110402208044100881fab00b83f42b400,0x7fc91037c1fc783fe487fc91035be06b7c08178147eff71dfd54bfaa97f552fdde5fd548561f42b401,0x83f8907f11f1103ed6c7fff90a856076cbd345801e7003cdfaedc0cf781e0effc45ff888b61b42b405,0x7ab6934df1eada3d5b47ab690ba663705b567585d33286b5fdd9c15817f766feecdfdd9d363942b440,0x8387101fe1ead9407f880ff1053ce08c0be51780706fdf2e0b31bfeb17ff73013cdf3438547a42b480,0x8ee1122ae1ae78426087c8a11698e2407bd8017c26ef84de2666c3a7976a2f0e9e5e9d09781a42b485,0x81dff03bfdda82c0eff81dfeff705fee0bfdc17fb830592e000040000800010000200000b63c42b500,0x82373046e5d3b1c11b98237300cd6019ac03358066b00cd6000040000800010000200000b61c42b501,0x8774305fa5bf23c240182fd3029420b8840a50814a0f8e921c25c036b7d8db00dade8838b47842b5c0,0x7f51106d61fd443fa887f510ff03209e23fc0c7f818ff031f9b6c250281a94fcdb5f9b68563902b640,0x8311906231ff86407fa80ff4f8466299ec28fb7a816fa8ae11fdc065b785330196e032d9763a02b680], by decide +kernel⟩
def L2a_aux261 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x7fc5909529e8b73fe2c7fc58ff17e1161c4cf979912fdafe1aa5be19976fe7015d60f899163202b690,0x7fe28ffc51ff8a3ff147fe290071200e2401c47bfaf06466000040000800010000200000563c02b700,0x7fe28ffc51ff8a3ff147fe2901ece03d9c07b37aa03034ee000040000800010000200000563402b710,0x816c702d8de388c0b63816c7000020000400008000100002000040000800010000200000563280b890,0x7e93afd275fa4ebf49d7e93b000020000400008000100001fabcbf5797eaf2fd5e5fabc9763480b910,0x7f028fe051fc0a4147c7f028fee75fdcebfb9d7f73b057be0627c0c4f8189f0313ddff69147880b9c0,0x803c300785e696c11a9803c2ff96dff2dbfe5b7fcb7020e5ffe23ffc47ff88fff11ffe20963080b9d0,0x8000900a91fdc2400047f888fe1e60982416ac7e5e2fe1e60685bedd07d4b101e0e03c18563200be90,0x7f98eff31dfe63bfcc77f98f000020000400008000100001f111c03398067300ce6019c8763400bf10,0x811e3023c60478c08f1788f6fa6c9f6e93ebc27d78507ee205a6c0b4d8127b0357605a68b479e86040,0x7997ef32fde65fc0f7f7997efee85cd0dbfba17f742fee861bd03f4e07e9c0fd381fa7047a3ce86100,0x7c384f8709f0e13e1c289698fe225fc44bf8897f112ff659fd1c3fa387f470fe8e1fd1c11634a86110], by decide +kernel⟩
def L2a_aux262 : {s : List ℕ // s.all L2a_aux234 = true} :=
  ⟨[0x7fde0ffbc1ff783fef07fde0fd625fac4bf5897eb130444205c3c0b878170f02e1df46405639486440,0x7ee4afdc95f682bf7257ee4b02a2e0545bcb498151702a2e000040000800010000200000ba3c486500,0x8166f02cdde3f6c0b378166f00002000040000800010000200164002c80059000b2001605a38486540,0x7e93afd275fa4ebf49d7e93afd5e5fabcbf5797eaf2fd5e60000400008000100002000017a3c886900,0x7ad1cf5a39eb473d68e8c68cfdeedfbddbf7bb7ef76fdeedfbddbf7bb7ef76fdeedfbdd97634886910,0x79fe702925fae9bf5d37eba6fd6ddfadbbf5b77eb6efd6de0000400008000100002000017a38886940], by decide +kernel⟩
def L2a_aux263 := ((((L2a_aux235.val ++ (L2a_aux236.val ++ L2a_aux237.val)) ++ ((L2a_aux238.val ++ L2a_aux239.val) ++ (L2a_aux240.val ++ L2a_aux241.val))) ++ ((L2a_aux242.val ++ (L2a_aux243.val ++ L2a_aux244.val)) ++ ((L2a_aux245.val ++ L2a_aux246.val) ++ (L2a_aux247.val ++ L2a_aux248.val)))) ++ (((L2a_aux249.val ++ (L2a_aux250.val ++ L2a_aux251.val)) ++ ((L2a_aux252.val ++ L2a_aux253.val) ++ (L2a_aux254.val ++ L2a_aux255.val))) ++ ((L2a_aux256.val ++ (L2a_aux257.val ++ L2a_aux258.val)) ++ ((L2a_aux259.val ++ L2a_aux260.val) ++ (L2a_aux261.val ++ L2a_aux262.val)))))
theorem L2a_aux264 : L2a_aux263.all L2a_aux234 = true := (L2a_aux17 (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux235.property (L2a_aux17 L2a_aux236.property L2a_aux237.property)) (L2a_aux17 (L2a_aux17 L2a_aux238.property L2a_aux239.property) (L2a_aux17 L2a_aux240.property L2a_aux241.property))) (L2a_aux17 (L2a_aux17 L2a_aux242.property (L2a_aux17 L2a_aux243.property L2a_aux244.property)) (L2a_aux17 (L2a_aux17 L2a_aux245.property L2a_aux246.property) (L2a_aux17 L2a_aux247.property L2a_aux248.property)))) (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux249.property (L2a_aux17 L2a_aux250.property L2a_aux251.property)) (L2a_aux17 (L2a_aux17 L2a_aux252.property L2a_aux253.property) (L2a_aux17 L2a_aux254.property L2a_aux255.property))) (L2a_aux17 (L2a_aux17 L2a_aux256.property (L2a_aux17 L2a_aux257.property L2a_aux258.property)) (L2a_aux17 (L2a_aux17 L2a_aux259.property L2a_aux260.property) (L2a_aux17 L2a_aux261.property L2a_aux262.property)))))

def L2a_aux265 := L2a_aux42 106 106 0 3 9 0x2f2e271405c2e180402010080402010080402010080402010080402010080402010080402010080401b784723ddc6e380402010080402010080402010080402010080401df337c38e18f76db9308f771b8e010080402010077be266e37bc32010080402010090cda6ca972b95e13d81b2209047840e7ac882412070c8633e170b80402010080402070c8633e170b863f1f9007f3fa01008040201008040201008040201008040201008040201008040201008040201007e431f9007f3fa01008040201008040201008040201008040201007f419fcfe80401f8fc86401fcfe80402010080401fcfe833fa0100804020100804020904823e1fcfe7f41a04fa80401fd02833ea01008040200fc8140a01008040201008040200fc8140a12fd7ec0dfafd80402010080402010080402010080402010080402010080402010080402010080401fb097ec0dfafd80402010080402010080402010080402010080401ff057fbfdfeff7ebf613037ebf601008040201007fbfe0aff7fbfe010080402010080c0602fb80c06030180bee030180c0602fb80c06030180bee030180402010080402030180bee0301 3 10
def L2a_aux266 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x40100401004010040100401003f0fc41f01c0c883fff8001,0x40701c12fbbef00c0900bfcfdbe70741704416845fff8007,0x401004010040100c02ff402ff3e6f8423014048475ff8011,0x3fafec0f00c02ffc0500401003ff003fcff4040815ff8017,0x40701c12fbbef00c0900bfcfdbe70741704416845bff8047,0x3ed0141d01404fdc0b00c0301bfaffbf6fdc0a4411ff8057], by decide +kernel⟩
def L2a_aux267 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x7f202839fc7f201812017f9fb826068260680d3feffc0affbff00c02ffbfeffc0701c0300c02144fff80a7,0x3dd004250040102becffc04ffc08f7bfd06bfc8465ff80b1,0x3f4f443d06419023eb00c0300bf3043e1014288805ff80b7,0x3f0fc4210240902beeffbff00bfaffbf703c0a4421ff80b9,0x7f9fe829fe7fa0180dff7fdfd8160381e03814bfeffc0affbff00c02ffbfeffc0701c0300c02140bff80ef,0x7a1e889212849f57e20d82a077fdfc79e0e8453f2fcc1702c0aff3fd0140501401003f1024081441ff80ff], by decide +kernel⟩
def L2a_aux268 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x401004010040100c02ff402ff3e6f8423014048474ff8111,0x400fa41900400fdc0b00c0301be700bfafec0e4414ff8117,0x3f0fc42102408fdc0b00c0301bf6febf302c064410ff8157,0x3d6f5c4307c1efc3f703c0f03c04ffbcf05c168804ff81b7,0x3e4f942d05414febf701c0702bff00be304c0e4400ff81ff,0x40100401004010040100401003f900c0b00c04083f7f8201], by decide +kernel⟩
def L2a_aux269 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x40701c12fbbef00c0900bfcfdbe70741704416845f7f8207,0x3feffc0affbff00c00ffc00ffbfafe4030140204757f8211,0x3f4ff41501404fdc0b00c0301bf2ffbfefdc0a44157f8217,0x40701c12fbbef00c0900bfcfdbe70741704416845b7f8247,0x3ed0141d01404fdc0b00c0301bfaffbf6fdc0a44117f8257,0x40100410fe3f900c06ffbfefec12fdc0f01c0a442f7f82a1], by decide +kernel⟩
def L2a_aux270 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x7f202839fc7f201812017f9fb826068260680d3feffc0affbff00c02ffbfeffc0701c0300c02144f7f82a7,0x40100410fe3f900c06ffbfefec12fdc0f01c0a442b7f82a9,0x3dd004250040102becffc04ffc08f7bfd06bfc84657f82b1,0x3d8fc414ff439023eb00c0300c0efc4090840888057f82b7,0x3ed0141d0140502beeffbff00bfefabfb04c0e44217f82b9,0x7f9fe829fe7fa0180dff7fdfd8160381e03814bfeffc0affbff00c02ffbfeffc0701c0300c02140b7f82ef], by decide +kernel⟩
def L2a_aux271 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x761d88822c8b1e77e6118760b7e5e77fe0b876bf6fdc0303c0eff3fd01405013fcff4050140414017f82ff,0x40100401004010040100401003f900c0b00c0408367f8301,0x40701c12fbbef00c0900bfcfdbe7074170441684567f8307,0x3feffc0affbff00c00ffc00ffbfafe4030140204747f8311,0x400fc40900408fdc0b00c0301be6fec0afec0e44147f8317,0x40701c12fbbef00c0900bfcfdbe7074170441684527f8347], by decide +kernel⟩
def L2a_aux272 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x3eafac2703c0efc41afc40f023f0fac0900c0884507f8357,0x40100410fe3f900c06ffbfefec12fdc0f01c0a44267f83a1,0x3f6fdc1b00c0300c08ff3fcff40f024090240888067f83a7,0x40100410fe3f900c06ffbfefec12fdc0f01c0a44227f83a9,0x3dd004250040102becffc04ffc08f7bfd06bfc84647f83b1,0x3d8fc414ff439023eb00c0300c0efc4090840888047f83b7], by decide +kernel⟩
def L2a_aux273 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x3ed0141d0140502beeffbff00bfefabfb04c0e44207f83b9,0x3f6fdc1b00c0300c08ff3fcff40f024090240888027f83ef,0x40100401004010040100401003f0fc41f01c0c883fdb8801,0x40701c0afcbf301405003fcfe3d305c1303c12445fdb8807,0x40100401004010040100401003fcfbc0d00c020435db8811,0x3f6fdc1b00c0301c07003fafd3cf02c10ffc108455db8817], by decide +kernel⟩
def L2a_aux274 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x40300c0300bf700c02ffbfeffbeb03c0b02c0a081bdb8847,0x3f8fe41cfe405013ff013fefe3cf0440b0140a8451db8857,0xed3b527c2709c390eb86fa3e8f73db22c4d1307f1fc8220280a02809fa802007f9fe81a048103feffc0affbff00c02ffbfeffc0701c0300c02280fdb88a7,0x3e0fe440fe3f902c0afcbfefcc22e4c0b05c0b4465db88b1,0x3ecfb410fe43500c08ff3fcff418f5c1304c128805db88b7,0x3f0ff420ff3fd01c00fec00fec10f3c0502c048461db88b9], by decide +kernel⟩
def L2a_aux275 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x7ee01835fb7ee01812017f9fb82a0782a078113feffc0affbff00c02ffbfeffc0701c0300c02144bdb88ef,0x40100401004010040100401003fcfbc0d00c020434db8911,0x3fafec1efebfb02c04fe3f8fe3c705409024088814db8917,0x3f6fdc1b00c0302408fdbfcfdbcd0240f0240e8450db8957,0x3e2f8c070ac2b00c08ff3fcff3e6f841d0741c8804db89b7,0x40100401004010040100401003f500c0d00c02043f5b8a01], by decide +kernel⟩
def L2a_aux276 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x40701c0afcbf301405003fcfe3d305c1303c12445f5b8a07,0x401004010040100c00ffc00ffbed00c0d00c0004755b8a11,0x3f4fd4250040101404ffbf8ffbd303c0900c0884555b8a17,0x40300c0300bf700c02ffbfeffbeb03c0b02c0a081b5b8a47,0x3f6fdc26fdc0302bf8ffbf8ffbcb064070340684515b8a57,0x3feffc1afdbf700c08ff3fcff41afc40902414882f5b8aa1], by decide +kernel⟩
def L2a_aux277 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x80df18560380e0d7e1f57ca077da0b83a0b8213feffc0affbff00c02ffbfeffc0701c0300c02144f5b8aa7,0x40100418fd3f500c0900bfcfdc1cfcc1102c10846b5b8aa9,0x3ecfe41cfe41102becffc04ffc10f9c0502c0484655b8ab1,0x3ecfb410fe435023eb00c0300c12fd40d0340c88055b8ab7,0x3ecff4150140502beeffbff00bfefcc0304bfe44215b8ab9,0x7ee01835fb7ee01812017f9fb82a0782a078113feffc0affbff00c02ffbfeffc0701c0300c02144b5b8aef], by decide +kernel⟩
def L2a_aux278 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x40100401004010040100401003f500c0d00c0204365b8b01,0x40701c0afcbf301405003fcfe3d305c1303c1244565b8b07,0x401004010040100c00ffc00ffbed00c0d00c0004745b8b11,0x3f6fdc26fdc0302402ff3f6ff3cd03c0903c0884545b8b17,0x40300c0300bf700c02ffbfeffbeb03c0b02c0a08125b8b47,0x3fcff40d0040100c02ff3ff003f1014030140204505b8b57], by decide +kernel⟩
def L2a_aux279 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x3feffc1afdbf700c08ff3fcff41afc4090241488265b8ba1,0x3f8fe41d013f900c08ff3fcff40d04c0701c0688065b8ba7,0x40100418fd3f500c0900bfcfdc1cfcc1102c1084625b8ba9,0x3ecfe41cfe41102becffc04ffc10f9c0502c0484645b8bb1,0x3ecff4150140502beeffbff00bfefcc0304bfe44205b8bb9,0xfcbf311bf2fcc1305c3ef1bc31b4693641d08180200802008020280a027f1fc82a0a859fe7f9401004010040100c02ffbfeffc050140d00400247f779601], by decide +kernel⟩
def L2a_aux280 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0xccd1383b3ecfbeb39c56fdafb155396c4495157fa0a829f87e20280a027f1fc8020c832068193fd02408ff3fd00c02ffbfeffbfd0240501404245f779607,0x401004010040100c02ff402ff40b01423014048475779611,0x3f105414ff3fcffc04ffc04ffbf504c0d01c0c8455779617,0xccd1383b3ecfc430dcaed1b52ff5e9564f93b57fa0a829f87e20280a027f1fc8020c832068193fd02408ff3fd00c02ffbfeffbfd0240501404245b779647,0x3f105414ff3fcffc04ffc04ffbf504c0d01c0c8451779657,0xe0b8397b8ee3bed3a44cfe2fd78ce75abf73cd80200831fa7ea0280a027f1fc82a0a82a048113feffc0affbff00c02ffbfeffc0701c0300c02240f7796a7], by decide +kernel⟩
def L2a_aux281 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x406fec06febfb00c00ffc00ffc0aff4070240604657796b1,0x406fec06febfb00c00ffc00ffc0aff4070240604617796b9,0xf5bd732bdaf6bfd1241cfe3ad27c531dc0313980200831fa7ea0280a027f1fc82a0a82a048113feffc0affbff00c02ffbfeffc0701c0300c02240b7796ef,0x401004010040100c02ff402ff40b01423014048474779711,0x3ef04c12febfaffc04ffc04ffbf70540f0240e8454779717,0x3ef04c12febfaffc04ffc04ffbf70540f0240e8450779757], by decide +kernel⟩
def L2a_aux282 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x11745d21b96e5bfb0a41100bd2f8bb50645320884a12849ee7ba0280a027f1fc7e1f88121084140701c06febfb00c02ffbfeffbfeffc0701c06267f539e01,0xf54c550bdaf6bf11ec2d00b78fd45b273e31b280a0e839fc7f20280a027f1fc7f208822028093fd02408ff3fd00c02ffbfeffbfd0240501404241f539e07,0x41304c12fbbef00c02ff402ff3f8fcc1105c168475539e11,0x3f105414ff3fcffc04ffc04ffbf504c0d01c0c8455539e17,0xccd1383b3ecfbd33fc6303aef1b521694315457fa0a829f87e20280a027f1fc8020c832068193fd02408ff3fd00c02ffbfeffbfd0240501404281b539e47,0x3f105414ff3fcffc04ffc04ffbf504c0d01c0c8451539e57], by decide +kernel⟩
def L2a_aux283 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0xff3fd5ac0300bf11ec2d00b792f4331d3bb11281204841fe7fa0280a027f1fc81a0681a008013feffc0affbff00c02ffbfeffc0701c0300c02240f539ea7,0x408ff408ff3fd00c00ffc00ffc08fec0501c040465539eb1,0x406fec06febfb00c00ffc00ffc0aff407024060461539eb9,0x41304c12fbbef00c02ff402ff3f8fcc1105c168474539f11,0x3e90c430fa3e900c0efdbf700bdb0bc1705c234414539f17,0x3ef04c12febfaffc04ffc04ffbf70540f0240e8450539f57], by decide +kernel⟩
def L2a_aux284 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x3fafec1efebfb02c04fe3f8fe3c70540902408881faba007,0x401004010040102402ff3f6ff3c304423013fe8475aba011,0x3fafec1efebfb02c04fe3f8fe3c70540902408881baba047,0x40501404fe3f8fdc0901c0500c08fec0500c04046faba0a1,0x40501404fe3f8fdc0901c0500c08fec0500c04046baba0a9,0x3e0f84290440502402ff3f6ff3fb033fb003fa8465aba0b1], by decide +kernel⟩
def L2a_aux285 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x3daf6c2f05c0b02402ff3f6ff40104bf4fec008461aba0b9,0x3feffc0affbff00c02ffbfeffbef01c0300c020816aba107,0x401004010040102402ff3f6ff3c304423013fe8474aba111,0x3feffc0affbff00c02ffbfeffbef01c0300c020812aba147,0x4010040100400f7c09083fd083ed02bfeffbda8826aba1a1,0x408fa40102408ffbf302bff02bf701c0b02bea4822aba1a9], by decide +kernel⟩
def L2a_aux286 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x3e0f84290440502402ff3f6ff3fb033fb003fa8464aba1b1,0x3f4fd41101405013feffbfeffc03013fd004000820aba1b9,0x3fafec1efebfb02c04fe3f8fe3c70540902408881f2ba207,0x401004010040102402ff3f6ff3c304423013fe84752ba211,0x3fafec1efebfb02c04fe3f8fe3c70540902408881b2ba247,0x401004010040100c0300bf700c0afb41d073f8882f2ba2a1], by decide +kernel⟩
def L2a_aux287 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x401004010040100c0300bf700c0afb41d073f8882b2ba2a9,0x3d902421023fd02402ff3f6ff402f94030240284652ba2b1,0x3d5014290140502c04fe3f8fe410f9bfeffc0a88212ba2b9,0x3feffc0affbff00c02ffbfeffbef01c0300c0208162ba307,0x401004010040102402ff3f6ff3c304423013fe84742ba311,0x3feffc0affbff00c02ffbfeffbef01c0300c0208122ba347], by decide +kernel⟩
def L2a_aux288 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x4010040100401004010040100404fdc0b02bfe08262ba3a1,0x4010040100401004010040100404fdc0b02bfe08222ba3a9,0x3d902421023fd02402ff3f6ff402f94030240284642ba3b1,0x3feffc0affbfeffbff01bfb01bf302bfb01bfa047fa3a401,0x804d153be6f9b5132c7d14bc8e63ff103870427aa0e839fc7f1fa81a06802007e204811fe7f93fd02408ff3fcfec0700c0300bf90140100400241fa3a407,0x41906418f43d0f641b0540f053daf83f3074168475a3a411], by decide +kernel⟩
def L2a_aux289 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x3fafec1efebfafac1502409023e7013f8fe3f88815a3a417,0x804d153be6f9b5132c7d14bc8e63ff103870427aa0e839fc7f1fa81a06802007e204811fe7f93fd02408ff3fcfec0700c0300bf90140100400241ba3a447,0x40501404fe3f8fdc0901c0500c08fec0500c04046fa3a4a1,0x40501404fe3f8fdc0901c0500c08fec0500c04046ba3a4a9,0x40900408fc3f8fdc0b00c0301c0efec0b02c064425a3a4b1,0x40d0040cfd3e8fc40f0240302416fe40b0440a8461a3a4b9], by decide +kernel⟩
def L2a_aux290 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x3feffc0affbfeffbff01bfb01bf302bfb01bfa0476a3a501,0x8a4095dc0f03b811acacfcbf8d0436fa3beee27b204841fe7f9fa81a06802007da02809fc7f13feffc0affbfefec0700c0300bf700bfeffbfe2416a3a507,0x3f4fd43cfd3f502402ff3f6ff3cf073e70440a8474a3a511,0x3fafec1efebfafac1502409023e7013f8fe3f88814a3a517,0x8a4095dc0f03b811acacfcbf8d0436fa3beee27b204841fe7f9fa81a06802007da02809fc7f13feffc0affbfefec0700c0300bf700bfeffbfe2412a3a547,0x3fcfc420ff3fcf4c2106c1503bfcfdbf0fabf08466a3a5a1], by decide +kernel⟩
def L2a_aux291 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x3faf5c1f07bfb02402ff3f6ff3ed05c0502c048464a3a5b1,0x3fb04c06febfb00c02ffbfeffbf302c0701c06081f8ba807,0x401004010040102402ff3f6ff3c304423013fe84758ba811,0x3fafec1efebfb02c04fe3f8fe3c70540902408881b8ba847,0x40501404fe3f8fbc0d02c0901c04fdc00ffc00046f8ba8a1,0x40501404fe3f8fdc0901c0500c08fec0500c04046b8ba8a9], by decide +kernel⟩
def L2a_aux292 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x400fb40d0140100403003ff003ff003ff003fe04658ba8b1,0x3feffc0affbff00c02ffbfeffbef01c0300c0208168ba907,0x401004010040102402ff3f6ff3c304423013fe84748ba911,0x4010040100400f7c09083fd083ed02bfeffbda88268ba9a1,0x400fb40d0140100403003ff003ff003ff003fe04648ba9b1,0x3fb04c06febfb00c02ffbfeffbf302c0701c06081f0baa07], by decide +kernel⟩
def L2a_aux293 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x401004010040102402ff3f6ff3c304423013fe84750baa11,0x3fafec1efebfb02c04fe3f8fe3c70540902408881b0baa47,0x40501404fe3f8fdc0901c0500c08fbc0500c04046f0baaa1,0x4010040100401004010040100402fec0b02bfe066b0baaa9,0x3f6fdc1afdc0300c02ff3fd00c0ef4c090240284250baab1,0x3fb04c06febfb00c02ffbfeffbf302c0701c0608160bab07], by decide +kernel⟩
def L2a_aux294 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x401004010040102402ff3f6ff3c304423013fe84740bab11,0x4010040100401004010040100404fbc0b02bfe08260baba1,0x3e90c40cfd3f4fc40f02403023f30440b013fe847f83ac01,0x735d546bb2ecb6926c9508be0ed463173eb0b27e208811fe7f9fe80a02802007fa0280a008003fb04c06febfafec0700c0300bfb01c0300c02241f83ac07,0x3c70fc1afdbf702c04fe3f8fe3fb0640d0340c883583ac11,0x804d153be6f9b5132c7d14bc8e63ff103870427aa0e839fc7f1fa81a06802007e204811fe7f93fd02408ff3fcfec0700c0300bf90140100400241b83ac47], by decide +kernel⟩
def L2a_aux295 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x40701c0afcbf2f8c1703c0f02c08fc404ff400442f83aca1,0x40501404fe3f8fdc0901c0500c08fec0500c04046b83aca9,0x400ff409003fd00403003ff004030140301402046583acb1,0x3f2ffc16ffbfefc40f02403023e901c00febf4847683ad01,0x8a4095dc0f03b6926c9508be0d64070038ef427b204841fe7f9fa81a06802007da02809fc7f13feffc0affbfefec0700c0300bf700bfeffbfe241683ad07,0x412f8c36f8be2fac1502409023cefb3e104410883483ad11], by decide +kernel⟩
def L2a_aux296 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x3fb04c06febfaffbff01bfb01bf703bff02bfe047f23b601,0x76238881fc7f1ed8be057e5f97ce1182dff7febfb04c06febfafec0700c0300bfb01c0300c02165f23b607,0x41906418f43d0f641b0540f053daf83f307416847523b611,0x76238881fc7f1ed8be057e5f97ce1182dff7febfb04c06febfafec0700c0300bfb01c0300c02165b23b647,0x401004010040101c0700beb00c0701c1304bfa482f23b6a1,0x401004010040101c0700beb00c0701c1304bfa482b23b6a9], by decide +kernel⟩
def L2a_aux297 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x3f506418fd3f4fdbfd053f1053e108bf305bf2883623b701,0x41906418f43d0f641b0540f053daf83f307416847423b711,0x3ef0dc12fbbeefac1502409023f30440501404883f03be01,0x76238881fc7f1ed8be057e5f97ce1182dff7febfb04c06febfafec0700c0300bfb01c0300c02165f03be07,0x42b0ac06efbbef04270841b083e0f0bf908c1c847503be11,0x3fafec1efebfb00c08ff3fcff4170440501404882f03bea1], by decide +kernel⟩
def L2a_aux298 : {s : List ℕ // s.all L2a_aux265 = true} :=
  ⟨[0x3fb04c06febfaffbff01bfb01bf703bff02bfe047603bf01,0x42b0ac06efbbef04270841b083e0f0bf908c1c847403bf11,0x3e2f8bbf0ac2afb3f31c3e6f83fcfdbf0fabf0847f88e801,0x3f0fc420fc3f100bff03bf6febeafbbe705c12443588e811,0x3f0fc420fc3f100bff03bf6febeafbbe705c12443488e911,0x3ecfb3d50741cf5c330ac2af3c1aefc16edc12443608eb01], by decide +kernel⟩
def L2a_aux299 := (((((L2a_aux266.val ++ L2a_aux267.val) ++ (L2a_aux268.val ++ L2a_aux269.val)) ++ ((L2a_aux270.val ++ L2a_aux271.val) ++ (L2a_aux272.val ++ L2a_aux273.val))) ++ (((L2a_aux274.val ++ L2a_aux275.val) ++ (L2a_aux276.val ++ L2a_aux277.val)) ++ ((L2a_aux278.val ++ L2a_aux279.val) ++ (L2a_aux280.val ++ L2a_aux281.val)))) ++ ((((L2a_aux282.val ++ L2a_aux283.val) ++ (L2a_aux284.val ++ L2a_aux285.val)) ++ ((L2a_aux286.val ++ L2a_aux287.val) ++ (L2a_aux288.val ++ L2a_aux289.val))) ++ (((L2a_aux290.val ++ L2a_aux291.val) ++ (L2a_aux292.val ++ L2a_aux293.val)) ++ ((L2a_aux294.val ++ L2a_aux295.val) ++ (L2a_aux296.val ++ (L2a_aux297.val ++ L2a_aux298.val))))))
theorem L2a_aux300 : L2a_aux299.all L2a_aux265 = true := (L2a_aux17 (L2a_aux17 (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux266.property L2a_aux267.property) (L2a_aux17 L2a_aux268.property L2a_aux269.property)) (L2a_aux17 (L2a_aux17 L2a_aux270.property L2a_aux271.property) (L2a_aux17 L2a_aux272.property L2a_aux273.property))) (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux274.property L2a_aux275.property) (L2a_aux17 L2a_aux276.property L2a_aux277.property)) (L2a_aux17 (L2a_aux17 L2a_aux278.property L2a_aux279.property) (L2a_aux17 L2a_aux280.property L2a_aux281.property)))) (L2a_aux17 (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux282.property L2a_aux283.property) (L2a_aux17 L2a_aux284.property L2a_aux285.property)) (L2a_aux17 (L2a_aux17 L2a_aux286.property L2a_aux287.property) (L2a_aux17 L2a_aux288.property L2a_aux289.property))) (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux290.property L2a_aux291.property) (L2a_aux17 L2a_aux292.property L2a_aux293.property)) (L2a_aux17 (L2a_aux17 L2a_aux294.property L2a_aux295.property) (L2a_aux17 L2a_aux296.property (L2a_aux17 L2a_aux297.property L2a_aux298.property))))))

def L2a_aux301 := L2a_aux42 1880 1880 1 2 4 0xd999448888888888888888888888888888889d949488888888888888888888888899d449888888888888888888944d998888888888884949d988888844999da888778888888888888888888888888888888a878788888888888888888888888888a778888888888888888888877a888888888888887878a888888877888a 5 8
def L2a_aux302 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x80808080808080808080808080808004040404040404040404040404040400103fff8000,0x80808080808080808080808080808004040404040404040404040404040400100fff8001,0x404040404042bfbfbfbfc3c0b4c0c6ac8087f800d,0x404040404040c0c0c0bdc5bfb9b3c8ac8381f801c,0x4141413b413ec1c1c1bbc6bdb1bdc9ac8081f801d,0x808080808080808080808080808080040404040404040404040404040404001007ff8023], by decide +kernel⟩
def L2a_aux303 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x40404040403fbfbfbfc2bf40c0c0c2148257f8024,0x40404040403fbfbfbfc2bf40c0c0c2148057f8027,0x8a8a4e8a8a9f636999998d5d9393935c0c0bdc0c0c1bebec1c1c13e414141150027f802b,0x40bebec141413f3f41c0c0404040410c8007f802f,0x403e40404240bebebfc1bfbfc1c0c08c8201f803c,0x403e3e424240bebebfc1bfbfbfc2c08c8001f803f], by decide +kernel⟩
def L2a_aux304 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x41413b414143c0babac6bbc4c4cabeac811778046,0x40c0bdc0c0bec1bebec1be41413e412ca11978052,0x3cc2bfc2c2bf423f3f3f47bebebbc1ac811178056,0x808080808080808080808080808080040404040404040404040404040404001001978073,0x3fbfbfbfc2be4141414142bfbfbfc2ac801178077,0x4040404040404040404040c03ec0408483c778084], by decide +kernel⟩
def L2a_aux305 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x4040404040404040404040c03ec0408483c178094,0x4040404040404040404040c03ec0408480c178095,0x4040404040404040404040c0c03e4084814178096,0x4040404040404040404040c0404040848047780a7,0x4040404040404040404040bec04040848049780b3,0x413b4141413ebebec1c1c0c0c0bdc3ac8241780b4], by decide +kernel⟩
def L2a_aux306 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x40bebfc0c0bfbfbfc0c0c0404040410c8041780b7,0x404040404040c0c0bebfc1c1bbc3c28c8387780cc,0x3e4438444440c0c0bac3c1c1bbc7c4ac8107780ce,0x4040404040404040404040c03ec040848389780d0,0x4040404040404040404040c03ec040848089780d1,0x40c0bdc0c0bfbfbfc1414040404041948109780d2], by decide +kernel⟩
def L2a_aux307 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x404040404042bfbfbfbfc3c0b4c0c6ac8381780dc,0x404040404042bfbfbfbfc3c0b4c0c6ac8081780dd,0x43bdbac3c3c43e3e41413ebebec4c4ac8101780de,0x41c1b8c1c1bcbcbfc5c5bf3f3f42485c8209780f0,0x42bfbcc2bfbfbfbfc2c2be3e4141442c8009780f3,0x42bcb9c2c2c4bebec1c1bf3f3f45422c8201780fc], by decide +kernel⟩
def L2a_aux308 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x424242423633c2c2c2c2bec7c7c7bbac8043382a7,0x4040404040404040404040c0404040848223382a8,0x41413b41413fbfbfbfc2bfc5bfc5c2ac8103382ce,0x41413e413e404040404043c23f4240948203382ec,0x80808080808080808080808080808004040404040404040404040404040400103a398308,0x80808080808080808080808080808004040404040404040404040404040400100a398309], by decide +kernel⟩
def L2a_aux309 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x80808080808080808080808080808004040404040404040404040404040400103839830c,0x80808080808080808080808080808004040404040404040404040404040400100839830d,0x80808080808080808080808080808004040404040404040404040404040400101039830e,0x80808080808080808080808080808004040404040404040404040404040400100239832b,0x80808080808080808080808080808004040404040404040404040404040400102039832c,0x41413e413e3fbfbfc1413fc2bfbfc11483c318384], by decide +kernel⟩
def L2a_aux310 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x42423c423c3dbdc0c3c3bdc3c0c0c3ac80c318385,0x424242423633c2c2c2c2bec7c7bbbbac814318386,0x4040404040404040404040c0c0c03e048243183a4,0x8c8c688c6877778989898f8f7d7d7d1c0c0bfc03fc04040404040c0bfc03f810383183cc,0x90906090608d8d8787879999639f635c0c0bdc3bdc2c2bfbfbfc3433d433d150083183cd,0x9c9c309c603d6da3a3a37dad7777a75c0c0bdc3bdbebec1c1c1c141414141150103183ce], by decide +kernel⟩
def L2a_aux311 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0xc2865686565b979191919999639f635c3403ec03ebf40c0c0c0c1413fc13e090203183ec,0x80808080808080808080808080808004040404040404040404040404040400103c538884,0x3c483c483c41bec1bec1b6c5c2c5b6aca0c538885,0x3f3c3f42423ebebec1c1bfbfbfbfc2ac8045388a7,0x8080808080808080808080808080800404040404040404040404040404040010385388cc,0x4040404040404040404040c03ec040848085388cd], by decide +kernel⟩
def L2a_aux312 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x8080808080808080808080808080800404040404040404040404040404040010105388ce,0x808080808080808080808080808080040404040404040404040404040404001038138adc,0x808080808080808080808080808080040404040404040404040404040404001008138add,0x808080808080808080808080808080040404040404040404040404040404001020138afc,0x808080808080808080808080808080040404040404040404040404040404001038118fdc,0x808080808080808080808080808080040404040404040404040404040404001008118fdd], by decide +kernel⟩
def L2a_aux313 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x80808080808080808080808080808004040404040404040404040404040400100fee9001,0x808080808080808080808080808080040404040404040404040404040404001017ee9002,0x80808080808080808080808080808004040404040404040404040404040400100d6e9005,0x4141413e3e43bdbdbdc241c1bbc4c01480a6e9009,0x4043403d403e413e3fc13f3f3f40c214a0d8e9011,0x41c4c03a403cc13cc1413f3f3f3f451480d0e9015], by decide +kernel⟩
def L2a_aux314 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x40404040403fbfbfbfc2c0c0c0b4c3ac8150e9016,0x404040404040c0bdc0bf42bfbfb9c4148100e901e,0x8080808080808080808080808080800404040404040404040404040404040010256e9024,0x40404040403ac3c0bdc0bfbfbcbcc5aca258e9030,0x424240bac0bec03ec0403fbfbfbfc2948250e9034,0x3f423f3f423dc0bdc0c0c0c0c0bdc0aca09869051], by decide +kernel⟩
def L2a_aux315 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x40403ec041bdc0c0c0c0bfbfc13fc114a11869052,0x4141413e3e3fc2bfc2c2bfbfbcbfc5ac809069055,0x42c2bfbfbfc0c0bdc0c0c040403d432c811069056,0x3fbfbfc2bfbdc3c0bdc0c0403d3d432ca21869070,0x40c0c0c0bdbdc6bdc0c0c2423939482c821069074,0x4040404040404040404040c0c03e4084814069096], by decide +kernel⟩
def L2a_aux316 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x404040404043c3b7bdc0c2c2bcc8c5ac8106690ce,0x40404040403f3f3f42423fbe414142948108690d2,0x41413e3e413ec1bebbc040c3c3c0b9148272a9220,0x44443e3e382bc6c6c6bac4c1bbbbc1ac8252a9224,0x404040404042bfbfbfbfbdc0c0c0c0ac80c289305,0x80808080808080808080808080808004040404040404040404040404040400100a289309], by decide +kernel⟩
def L2a_aux317 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x80808080808080808080808080808004040404040404040404040404040400101228930a,0x808080808080808080808080808080040404040404040404040404040404001022289328,0x41bec1c1bbbf3f3f42423fbfc2bfc2ac816209382,0x414141413b40bdbdc3c3bec1c1c1c1ac80c209385,0x80808080808080808080808080808004040404040404040404040404040400100fca9801,0x80808080808080808080808080808004040404040404040404040404040400100d4a9805], by decide +kernel⟩
def L2a_aux318 : {s : List ℕ // s.all L2a_aux301 = true} :=
  ⟨[0x41473b3b413cc2bcbfbfbcbcc2bfc5ac80d8a9811,0x40423e40403fc1bfbdc03ec2c0c0be048254a9824,0x3e42403e423fc1bfbec0bec0c0bfc18c80d0a9a15,0x36c2c5b9bfbd403d404040c0c6babdac8250a9a34], by decide +kernel⟩
def L2a_aux319 := ((((L2a_aux302.val ++ L2a_aux303.val) ++ (L2a_aux304.val ++ L2a_aux305.val)) ++ ((L2a_aux306.val ++ L2a_aux307.val) ++ (L2a_aux308.val ++ L2a_aux309.val))) ++ (((L2a_aux310.val ++ L2a_aux311.val) ++ (L2a_aux312.val ++ L2a_aux313.val)) ++ ((L2a_aux314.val ++ L2a_aux315.val) ++ (L2a_aux316.val ++ (L2a_aux317.val ++ L2a_aux318.val)))))
theorem L2a_aux320 : L2a_aux319.all L2a_aux301 = true := (L2a_aux17 (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux302.property L2a_aux303.property) (L2a_aux17 L2a_aux304.property L2a_aux305.property)) (L2a_aux17 (L2a_aux17 L2a_aux306.property L2a_aux307.property) (L2a_aux17 L2a_aux308.property L2a_aux309.property))) (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux310.property L2a_aux311.property) (L2a_aux17 L2a_aux312.property L2a_aux313.property)) (L2a_aux17 (L2a_aux17 L2a_aux314.property L2a_aux315.property) (L2a_aux17 L2a_aux316.property (L2a_aux17 L2a_aux317.property L2a_aux318.property)))))

def L2a_aux321 := L2a_aux43 9 0x322db6db01b71e804020100804020100804020100804020100804024ae572b024b2c903a9d4c585cf1b7916dc79b6c072c964b2c72b01d52085cf1d4c58040201008040201008040201006db6f231e6db01d50b904f1d4c58040201008040201008040201007cbb1d96c7cb2a010080402010072b95cb3672cd9b6db6db03231e85ba9d4c5904f1d8f97cb29d96c 6 13
def L2a_aux322 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x20010008004002001000800400200100080040020010008000123fff8000,0x1e58f2c7965091e58f4d7a6c7e5e9b0d37dfbefdf7efbf8a2d220bff8001,0x1e8af457a2bd1674f000800400200100059fc0c6027013a2b96a417f8007,0x1f54faa7933eaa46501f80fc0f603f03d7e2bf15f8afc58938aa487f800d,0x1a9ed4f7f4be3ecb706d836c1b60db07977e3bf1df8efca8a224007f800f,0x2001000800400200100080040020010007fe3ff1ff8ffc80a0120b8f8011], by decide +kernel⟩
def L2a_aux323 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x1c4efdd821befe43aff67fb3fd9fed0327ddbf65f76fbb89d8aa010f8017,0x1eacf567ab3d5a6a4fd77ebbf5dfaf0cd7ebbf5dfaefd7866972080f801d,0x1f56fab819beae242fed7f6bfb5fdb05f7f93fc9fe4ff2823074000f801f,0x1c2b09d886427621906e7f53fa9fd4fea800400200100080004235778026,0x1d8aec583f41fa1f8fdb7edbf31ff2fea80fc07e03f07f8dd04a3477802e,0x1f76fbb8153eee1d4fde7d5c06a03501a77541861650a385904a35078036], by decide +kernel⟩
def L2a_aux324 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x171ab8d806c03717eead756bab5d5b27985242921492e4a38226b407803e,0x1fcafe57f2bf9610f005802bf9e00b005866c3360870cd8668b21c77804c,0x1ce123c67539c2b15105882c9b524b1057c4be25f12f8f926a2a1c07805c,0x13cef518ecda6de070237a8c08e0470237623cf1d895b47622e201f78061,0x1bf90b188142c620508c7f53f6dfd4fdb7fdc029ff700a7fd84895778066,0x1d62eed7e5cae672ef287a33c2a15104e796bd2de1f1b58cb8aa1477806e], by decide +kernel⟩
def L2a_aux325 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x1eecf7682a3dda3a903b7eac0eda8312b6aac10e0db04f8ae8aa15078076,0x1a47005862c01641300a8054029d511307ecbf65fb2fd987f8aa01078077,0x18d6fa787a3e9e758fbe7df3ef98752467d43ea1f50fa89181021407807e,0x1f42fa176acdcddaaffd7febff6066ffd7bf3df9efd2c07bf16208f780c1,0x1ffefff46fbffee4af29794cb5de5325f8b1458a2c51628b12ea4c0780dc,0x1eaaf557aabd566aefad7d6beb5f5b19f7fe3ff1ff90147fe17a480780dd], by decide +kernel⟩
def L2a_aux326 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x1d4eea77f5cdd5f52ff67fb3fda064ff67a0bd05e833bb7a096400f780e1,0x1d62eb17e5cbd672ef2d796bc3e15b0537943ca1e151ec8c90aa047780ee,0x19c6fad878cc95f5b00d7e8c03601affb7b13e79ec52da7b116215f08160,0x1e56ff1849c63dda2fcf7e7bf3e1eafcf7f63fb1fd90647f60a401f08161,0x1f67019831c215f6700080040020010007a7c02601305582082215708166,0x200f00782c4149e8301680b405a04b01673340f607b07983504a01708167], by decide +kernel⟩
def L2a_aux327 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x201d00e83ec17ded9000800400200100073ac1aa0d50978350441470816e,0x189ec4f7d1e1e5f46ff97fcbfe6046ff97003801c01a007003a204f081e0,0x1d94eca83d5179d94f897c4be264a6f897c4be25f132537c49e200f081e1,0x1f32f998734bd9f32fb37d9bece134fb37e9bf4dfa71bc89a904047081ee,0x1f9f0777e7c1ddf9efab7ffc105fff06b7e03faa058fea82b0a20bbb8201,0x1e94f4a8b63d2a2d8f8f7c7c3c5f1f0d37c7be3e1e2f8f8698aa433b8203], by decide +kernel⟩
def L2a_aux328 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x1f130cd773be263630708804269ead0707e8bf45fa2fd18758a2093b8205,0x1f890127d7bf121e7010808407dedd0827f9bfcdfe6f9085204a0a3b8209,0x1f4afa585b3e9616cff6802bfd9fed0b681dbc1a05902c876042023b820b,0x1d711ac6f03c926e8f1b86bc26dbeb0e37c6be35f1af6f92e962083b820d,0x1ff304d7fcbf91ff2f9a7e23f9605b063805407e080fb68158420b8b8211,0x1fc6fe37f8bf8610afab7f1bfa5fbb0cf7fe3ff2198f6e830062030b8213], by decide +kernel⟩
def L2a_aux329 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x1a595fc54c34b2fd0fe985abfa5a034517b9cc0dee6c8b9edc64090b8215,0x1f0cf867993e1a88501f80fc16dcbb1e77bbbdde15eeb191d9620a0b8219,0x1f4afa57d2be9638efd27e941ddf6f119829bfb60a0f908790a2020b821b,0x1f5afad7a0beb6416fe17f0bf85fc30c58004002138f8e8390a2080b821d,0x1e70f38a333ce1d74e555f8c3162cf2c9783bc1e7b6f07855a2203838231,0x1ec6f63877bd8e30aeb67a9422a02514a7dfbefe1eef9581b8a403038233], by decide +kernel⟩
def L2a_aux330 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x1e6cf368ca3cda328dfb841c47dbf71e57eabf55fe6fd585c8a21603823a,0x1fcb0367f2c0d9fcaff7807bfe601eff9800400200100080000209b38241,0x1f0d0e87fac11a16afe7814bff1ff8ffc81b40d9fcafe57f28421c33824c,0x1f731b77ebbaddfaeee1827c37de2f08b7ed3d29fb501688916a1d838250,0x1f8b12d7e2bfa5f36f93805bf3e06b0537df3fa1fd0fe88540a209838251,0x1fdb0237e93fa2092fe380c4061fdb000805402a01500a81400a1d038254], by decide +kernel⟩
def L2a_aux331 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x1d2d2fe6a63a5a7e8df5844c08ddcb2577c5c54df16e4d8dfa2209038255,0x1eb90d67783e4a374feb7f5c2adf52feb826c11e09b04d8688a21c03825c,0x2081040848c102122db783dc1b20f706c8463fa9fb6fea7ed8489433826e,0x1fe90907e53fd1f94fd57eabfcdfab0b97e2bf15f8afc58938a20e838290,0x1fd70157f5c1a5f82f8b7dac02e0e70377f73fba184f848220a20a838291,0x1f0301d7c0be063befd57eabfcdfab0b981c403a0710388cd0a20e038298], by decide +kernel⟩
def L2a_aux332 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x1ed50907b53daa39101980cc2bde9b085805bf85ff2fbd87a8aa4a038299,0x1d5ceaec853ab99f0503887c43e61b517725b92ee72e4b8c9c62028382b1,0x1eeb12b7a2c4c5eeaf5980cc06608701980040020010008000a208b382c1,0x1f490e87d23e91f48fe37f1c1fdf7301f803bf7600f0078038a20c8382d0,0x1f931257e4bf85f3efdd7eebf7606305b7f43fa1fe8fe88540a2088382d1,0x1e4109a75a3d5a2fcf77839c1560ab05b7fdbfee032ffb7fd8aa0c0382dc], by decide +kernel⟩
def L2a_aux333 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x1f6303f7b4bec628afcb7f8bf75fbb0ad809404a024fb481d064080382dd,0x1aaafc57e2ccc5d92f3b7f1c94dfa8ee77d83f21f611997d816203b88301,0x1f6706d863becdf66f51811c08e0470237f43fa1fd0fe883c0b417388302,0x1ec4fae8c940b1f08efb7efc49dfbf04180fbb5e03f05583b8a203388303,0x20acfe185b3f85ea2fe97fabfd5feb0437f8bfc6000ff181e0489638830a,0x1c42e758ccd39dceadba75b482a2b900c76cbb6645b40d69da2417b08320], by decide +kernel⟩
def L2a_aux334 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x1c1507a8494c09d34e7d792c656342f617dcbee5f731a57b296203b08321,0x19a2fb3a7fc10dbeece86c84b123fcfc4829b38642b05378a96217808330,0x1aead75927df75aeab166ed45626111587c7be3e61b5f554bba406b083a0,0x1f9efcf838c5b5d6afdb7edbf6e172fdb8013d520050c27f20a202b083a1,0x1cf8fd883d4651f8cffb80cbfedff6ffb7ddbe75f771777dd8a204b083e0,0x1fd2fe97c9c10610300f807c075f4f00f7fe3ff202cffa7fe02a4819860d], by decide +kernel⟩
def L2a_aux335 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x20010008004002000ffd7febff5ffb00f7edbf6e0a6fdb8208720b898611,0x1f78fbc8aa3ef1f78faf7d7c655f5efaf7a8bd4626ef518c297203098613,0x1f4101e7bb3e8231904d847c2b5e2b04d7dfbece032fbf87b8a409098615,0x203501a7bf406a034f557aaca75eab00f803c01e00f0078609720809861d,0x1fd30617f4bfedfd300080040020010007f7bfbdfdefef82a87209818651,0x1ff2ff974ec5fdff300080040020010007f4bfa608cfe980b102089186c1], by decide +kernel⟩
def L2a_aux336 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x209304971fc126092ffa7fd41b1f4d0007aebd760230118899620c8186d0,0x1ff2ff97fcc08dff2fff7ffbffdfff0058004002001000800034088186d1,0x1f66fb3833c299ec4ff27f94281fe4f9b7c1be0e06308881884203988701,0x1f84fc282c4395efafc27e14162086fe37e13f0a0b10a07e104407908720,0x1f62fb183ec6a5d52f957cac24616af957d33e9a1450c67d30a403908721,0x1f30f989223f99d80eba75d456a1e2fce75d3aea2b50737e70a207808730], by decide +kernel⟩
def L2a_aux337 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x1fe4ff2818c2f9ee8f807f1c07208d01c7cf3f220c90a67e404405908760,0x1f58fac8543eb2151005802bf9e00b00580040020010008000b43477082e,0x1f8efe582a3f960a8ffb80cbfb2032fec802c015fed0057fb0541477086e,0x1fdefef899bfbdfdf00a805402a014fce80bc05df1b01780b97404f708e0,0x1f14f8a8df3ea21d9050828408e046f6f80a4051fcf05f7d5974047708ee,0x205f02f868c0be05f0af851c126146d1f61441e23b507884b0a215700966], by decide +kernel⟩
def L2a_aux338 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x1f84ffe8503ff9ffcfe780bbef602f01766642921490a48520b21470096e,0x200100080040020010008004002001000800400200100080001233689102,0x1ff317f7fcbfe5d3afe97f4c059fd3046800400200100080010a71689106,0x1fb10cb7c2432de6d00080040020010007e4bf260dcfc983708231609126,0x1f8afc57274a79f8b00080040020010007c83e4203af908d19043060912e,0x1e2b1f978ac7e5d9f00080040020010007c2c0b60f302d83c92211609166], by decide +kernel⟩
def L2a_aux339 : {s : List ℕ // s.all L2a_aux321 = true} :=
  ⟨[0x1ebb34d640cf75c56fec7f63fb20c8fec61ec0b605b02d987a241060916e,0x2001000800400200100080040020010007fabfd602cff580b0143060192e,0x1f6b0967dac259f6afee8123fba048fee6ae454a2a51528a91d41060196e,0x20010008004002000ff97fcc039ff300e80040020010008001d22cb72080,0x1fb6fdb7edbf6e173000800400200100080040020010008000b22c37208c,0x1fb6fdb8253f6e095005802bfda00aff6802c015fed0057fb054243728ae], by decide +kernel⟩
def L2a_aux340 := ((((L2a_aux322.val ++ L2a_aux323.val) ++ (L2a_aux324.val ++ L2a_aux325.val)) ++ ((L2a_aux326.val ++ L2a_aux327.val) ++ (L2a_aux328.val ++ (L2a_aux329.val ++ L2a_aux330.val)))) ++ (((L2a_aux331.val ++ L2a_aux332.val) ++ (L2a_aux333.val ++ L2a_aux334.val)) ++ ((L2a_aux335.val ++ L2a_aux336.val) ++ (L2a_aux337.val ++ (L2a_aux338.val ++ L2a_aux339.val)))))
theorem L2a_aux341 : L2a_aux340.all L2a_aux321 = true := (L2a_aux17 (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux322.property L2a_aux323.property) (L2a_aux17 L2a_aux324.property L2a_aux325.property)) (L2a_aux17 (L2a_aux17 L2a_aux326.property L2a_aux327.property) (L2a_aux17 L2a_aux328.property (L2a_aux17 L2a_aux329.property L2a_aux330.property)))) (L2a_aux17 (L2a_aux17 (L2a_aux17 L2a_aux331.property L2a_aux332.property) (L2a_aux17 L2a_aux333.property L2a_aux334.property)) (L2a_aux17 (L2a_aux17 L2a_aux335.property L2a_aux336.property) (L2a_aux17 L2a_aux337.property (L2a_aux17 L2a_aux338.property L2a_aux339.property)))))

-- Each interval uses its own Boolean coverage test. PLift keeps each
-- proof in a transparent, separately checked definition.
def L2a_aux342 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([103,111,127,239,247,255,511,619,635,687,695,703,750,751,758,763,766,767,955,959,1022,1023,1743,1751,1759,1775,1781,1783,1789,1791,1887,1915,1917,1919,2013,2015,2046,2047,4063,5875,5879,5943,5951,6011,6014,6015,6142,6655,7103,7166,7167,8159,15871,615,623,639,759,921,1780,1788,5872,5873,5911,5919,5948,5949,5950,6654] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 103 15871 0 [5960368231,5960368239,5960368255,5960368367,5960368375,5960368383,5960368639,5956469355,5956469371,5842928303,5958533815,5842928319,5923209966,5842928367,5923209974,5842928379,5923209982,5842928383,5842928571,5842928575,5923210238,5842928639,5710808783,5942019799,5710808799,5710808815,5939955445,5839030007,5710808829,5710808831,5942019935,4785964923,5939955581,4785964927,5710809053,5710809055,5923211262,4785965055,5942022111,5956474611,5839034103,5958539063,5958539071,5841098619,5923215230,5841098623,5923215358,5960374783,5842934719,5923216382,5842934783,5942026207,5960383999] (L2a_aux51 103 15871 0 8 0xf26a68686a6a808080808080acac6a6a6a6aacac6a6a6a6af36969696969f369696969696af268686a6aacac6a6a6a6aacac6a6a6a6a69f36969696969f3696969696a6aba9a6c6c8080808080807171b97777777171b97777776a6a9aba6c6c717177b97777717177b977778080808080807c7c82828282808080808080 5 12 [181896,152776,153224,181448] L2a_aux63
      ⟨by decide +kernel, by decide +kernel, L2a_aux64, by decide +kernel⟩) (by decide +kernel)
  have h1 := L2a_aux53 hp h 103 32359 0 [5960368743,5956469359,5956469375,5923209975,3582198681,5442668276,5442668284,5442672368,5438772977,5570893591,5570893599,5537634108,5537634109,5537634110,4715780606] (L2a_aux51 103 32359 0 11 0x35a324660cc1f23e481d03a0740e7c8f9266bd77aef5debbd799af5debbd77aef5e004008010020040080100200400801001926b4660cc1f23e47af335ebbd77aef5debccd7aef5debbd78010020040080100200400801002004007dcfba36424794f29f73ee849091f73ee8ad15a4931e7a4f4a2b456924c79e93d27dcfba1246c794f2a2b45663d249e93d28ad1598f4927a4f49fc3f8730e62384707f0fe1cc3988e11c1fc3f8730e6238470 3 13 [181896,152776,153224,181448] L2a_aux68
      ⟨by decide +kernel, by decide +kernel, L2a_aux69, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have sub : ∀ i ∈ ([103,111,127,239,247,255,511,619,635,687,695,703,750,751,758,763,766,767,955,959,1022,1023,1743,1751,1759,1775,1781,1783,1789,1791,1887,1915,1917,1919,2013,2015,2046,2047,4063,5875,5879,5943,5951,6011,6014,6015,6142,6655,7103,7166,7167,8159,15871,615,623,639,759,921,1780,1788,5872,5873,5911,5919,5948,5949,5950,6654] : List ℕ), i ∈ ([103,111,127,239,247,255,511,619,635,687,695,703,750,751,758,763,766,767,955,959,1022,1023,1743,1751,1759,1775,1781,1783,1789,1791,1887,1915,1917,1919,2013,2015,2046,2047,4063,5875,5879,5943,5951,6011,6014,6015,6142,6655,7103,7166,7167,8159,15871] : List ℕ) ∨ i ∈ ([615,623,639,759,921,1780,1788,5872,5873,5911,5919,5948,5949,5950,6654] : List ℕ) := by decide +kernel
  rcases sub _ hb with e|e
  · exact ((h0 _ e hs).1 rfl).elim
  · exact ((h1 _ e hs).1 rfl).elim⟩

def L2a_aux343 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([31,63,671,927,4095,5887,6143,7071,8191,16383,32767,15,61,126,254,510] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 31 32767 0 [5960368159,5960368191,5960368799,5960369055,5960372223,5960374015,5960374271,5960375199,5960376319,5960384511,5960400895] (L2a_aux51 31 32767 0 10 0xdc18d6358d6365c85e177a5e97a61785de985de97a61785de97a6177a61785de97a5e985e17ae1c4711c471238637706358d6365c7a61785de97a6177a6177a6177a6177a6177a5e985e17712b8711c4712386358ddc18d6365c7a5e985e177a6177a5e985de985e17711c4ae1c4712386358d637706365c7a5e97a61785e17711c4712b8712386358d6358ddc25c711c4711c4ae238802008020080200 4 13 [181896,170192,88152,119904,144488,47888,51024,72472,140120,107360,146056,177416,87816,120912,51864,142024,108872,152272,144208,181336,169240,169632,105120,43744,83560,104616,50408,71912,78632,173664,46432] L2a_aux72
      ⟨by decide +kernel, by decide +kernel, L2a_aux73, by decide +kernel⟩) (by decide +kernel)
  have h1 := L2a_aux53 hp h 15 26895 0 [5960368143,2892234813,1818755198,1818755326,1818755582] (L2a_aux51 15 26895 0 10 0xe89926499264a16802008020080200802008020080200802008020080200802008020080200802008020080200223ac7a9ea7aa0e8020080200802008020080200802008020080200802004bf7575dd775dd7221eaeb1ea7aa0e8020080200802008020080200802004bdd7dd5d775dd7221ea7abac7aa0e8020080200802004bdd775f7575dd7221ea7a9eaeb20e4bdd775dd7dd5d790a4290a42908b6 4 14 [181896,180944,181336,177248,176912,172824,174280,177416,170136,169632,172768,170192,181840] L2a_aux77
      ⟨by decide +kernel, by decide +kernel, L2a_aux78, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have sub : ∀ i ∈ ([31,63,671,927,4095,5887,6143,7071,8191,16383,32767,15,61,126,254,510] : List ℕ), i ∈ ([31,63,671,927,4095,5887,6143,7071,8191,16383,32767] : List ℕ) ∨ i ∈ ([15,61,126,254,510] : List ℕ) := by decide +kernel
  rcases sub _ hb with e|e
  · exact ((h0 _ e hs).1 rfl).elim
  · exact ((h1 _ e hs).1 rfl).elim⟩

def L2a_aux344 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([4061,5871,6007,8157,4060,39,47,617,633,655,663,761] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 239 32495 0 [2892238813,5960373999,5020850039,2892242909] (L2a_aux51 239 32495 0 12 0xcd168d68d68d7c47c48d27e27e27e27c47c48d27e27e27e27c47c48d27e27e27e27c47c480080080080080080080080080080080080077ca9477c77c77c77c7c48788787c47c47c47c48787c48787c47c47a69c27a67a67a67a67a69c27a67a67a67a677c77ca9477c77c77c7c47c48788787c47c47a67a69c27a67a67a67a67a69c27a67a67a677c77c77ca9477c77c7a67a67a69c27a67a67a67a67a69c27a67a68008008008008008006a26a26a26a2abcabc800800800800800800 5 15 [181896,174280,177416] L2a_aux82
      ⟨by decide +kernel, by decide +kernel, L2a_aux83, by decide +kernel⟩) (by decide +kernel)
  have h1 := L2a_aux53 hp h 4060 4060 1 [5960372188] (L2a_aux51 4060 4060 1 2 0xfd5aaaaaaaaaaaaaaafd5aaaaaaaaaaaafd5aaaaaaaaa57faaaaaa57faaa57f 4 5 [181896,66403,178305,181826,69980,69917,146049,178242,145986,178312,146056,181889,69987,34147,66396,34140,66333,34077] L2a_aux86
      ⟨by decide +kernel, by decide +kernel, L2a_aux87, by decide +kernel⟩) (by decide +kernel)
  have h2 := L2a_aux53 hp h 39 12351 0 [5960368167,5960368175,5912429161,5912429177,5813568143,5929173655,5912429305] (L2a_aux51 39 12351 0 16 0xf52296ae3afe37d437d4c98a800080008000800080008000a1e19bab636563a163a197cd800080008000800080008000800080008000800080008000bdbb9aed5d615d9d5d9d8ebd96aef5223afe37d437d4c98a9baba1e1636563a163a197cd8000800080008000800080008000800080008000800080009aedbdbb5d615d9d5d9d8ebd73e473e492988f6e8f6e66c4800080008000800080008000800080008000800080008000847e847e8988865e865e60c06be26be283caa00880a083ca779a779a83ca849c849c83ca77d777d7878b85ba8281808c6be26be283ca80a0a00883ca77d777d7878b828185ba808c800080008000800080008000 6 21 [181896,153168,153224,181840] L2a_aux93
      ⟨by decide +kernel, by decide +kernel, L2a_aux94, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have sub : ∀ i ∈ ([4061,5871,6007,8157,4060,39,47,617,633,655,663,761] : List ℕ), i ∈ ([4061,5871,6007,8157] : List ℕ) ∨ i ∈ ([4060] : List ℕ) ∨ i ∈ ([39,47,617,633,655,663,761] : List ℕ) := by decide +kernel
  rcases sub _ hb with e|e|e
  · exact ((h0 _ e hs).1 rfl).elim
  · have sub : ∀ b ∈ ([4060] : List ℕ), b ∈ ([1880,1884,2012,4060] : List ℕ) := by decide
    exact ⟨sub _ e,(h1 _ e hs).2⟩
  · exact ((h2 _ e hs).1 rfl).elim⟩

def L2a_aux345 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([2012] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 2012 2012 1 [5960370140] (L2a_aux51 2012 2012 1 7 0x2a4080f1c388102040810204081020408102040810204081020408102040810245290720c1810204081020408102040810204081020408102040912291c8306040810204081020408102040810204078e1c548102040810204081020408100e41832294881020408100e418322452 4 9 [181896,66403,178305,69980,178312,181889,69987,66396] L2a_aux99
      ⟨by decide +kernel, by decide +kernel, L2a_aux100, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · have sub : ∀ b ∈ ([2012] : List ℕ), b ∈ ([1880,1884,2012,4060] : List ℕ) := by decide
    exact ⟨sub _ e,(h0 _ e hs).2⟩⟩

def L2a_aux346 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([110,238,246,922,923,954,956,957,958] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 110 16879 0 [5960368238,5960368366,5020844278,3582198682,3582198683,3582198714,2642674620,2642674621,3581969342] (L2a_aux51 110 16879 0 16 0xbd05336b82eb82eb84dd84dd7f0384f17f037f037f037f0380008000800080008000800080008000800080008000800097f77b357b357b357b357b358000800080008000800080006021b34f7a017a01781b80738000800080008000800080008000800080008000800080007f0384f17f037f037f037f037f0384f17f037f037f037f03602167299855985575a592678000800080008000800080007f0384f17f037f037f037f037f0384f17f037f037f037f03602167299855985575a592677f0384f17f037f037f037f037f0384f17f037f037f037f0372dd6b9f72dd72dd9de59de572dd6b9f72dd72dd9de59de572dd6b9f72dd72dd9de59de5 6 20 [181896,181448] L2a_aux111
      ⟨by decide +kernel, by decide +kernel, L2a_aux112, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · exact ((h0 _ e hs).1 rfl).elim⟩

def L2a_aux347 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([107,123,685,691,701,1749,1885] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 107 6523 0 [5960368235,5960368251,5813568173,3963880115,5813568189,5939955413,5942019933] (L2a_aux51 107 6523 0 14 0xfa9d825609547d7925e49800200080020008002000800200080020008002000c485c93724dc93724dc93c561c887221c887221c88c561c887221c887221c885a7765f569dc07974db83c435cbb72edc7f71fdc7f800200080020008002000800200080020008002000826ed19724dc93724dc935a755a7d97dc076e0e5d3800200080020008002000826dc93b465c93724dc938002000800200080020007f9dfe77f9e07d7f9dfe77b5201e807a0b4807a01e7b5201e807a0b4807a01e7c2e0eb75260eb83ae0eb6da60eb83ae0eb83ae0eb7c2dd4983ae0eb83ae0eb 5 19 [181896,178305] L2a_aux123
      ⟨by decide +kernel, by decide +kernel, L2a_aux124, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · exact ((h0 _ e hs).1 rfl).elim⟩

def L2a_aux348 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([2014,7101,15870,102] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 254 32766 0 [2892236766,5019016125,5960383998] (L2a_aux51 254 32766 0 15 0x3ed8331a6634cc69a40b481a3dd03a925324a6a3dd47ba8f724a681d4929a8f751eea3dc929925340eaa3dd47b9e0b3c16782cf05a9c93c168229045208a41147bb0f760df475587b3ef67dce0b9c137d16452c8a284889a91350df459145091645226a44d480010002000400080010001da5578e7694ed29da53b4a37d0f67faac3d9f7382e704df42848b229645226a44d480010002000400080010001da53b4aaf1ced29da53b4a37d0f67decff5587382e70600040008001000200040007694ed29da5578e7694ed2abb820bc417882f377657708001000200040008001000270231fc63f8c7f27024e04 5 19 [181896,174280,177416,178312,181448,173832] L2a_aux130
      ⟨by decide +kernel, by decide +kernel, L2a_aux131, by decide +kernel⟩) (by decide +kernel)
  have h1 := L2a_aux53 hp h 102 102 0 [5960368230] (L2a_aux51 102 102 0 5 0x34e739ce84210842108421084210842108421084210841da739ce8421084210842108421084210842108c63173a10842108421084210842108c63173a1084210842108423173a31842108423173a31 1 5 [181896,152090,153224,180762] L2a_aux135
      ⟨by decide +kernel, by decide +kernel, L2a_aux136, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have sub : ∀ i ∈ ([2014,7101,15870,102] : List ℕ), i ∈ ([2014,7101,15870] : List ℕ) ∨ i ∈ ([102] : List ℕ) := by decide +kernel
  rcases sub _ hb with e|e
  · exact ((h0 _ e hs).1 rfl).elim
  · exact ((h1 _ e hs).1 rfl).elim⟩

def L2a_aux349 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([1884] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 1884 1884 1 [5960370012] (L2a_aux51 1884 1884 1 7 0x37c59714630810204081020408102040810204081020408102040810204081022ef96322b08102040810204081020408102040810204081020409123321432204081020408102040810204081020408a3186f8b2e04081020408102040810064561177cb810204081010a19122466 5 11 [181896,41259,153168,69987] L2a_aux146
      ⟨by decide +kernel, by decide +kernel, L2a_aux147, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · have sub : ∀ b ∈ ([1884] : List ℕ), b ∈ ([1880,1884,2012,4060] : List ℕ) := by decide
    exact ⟨sub _ e,(h0 _ e hs).2⟩⟩

def L2a_aux350 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([45,121,659,693] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 45 24877 0 [5960368173,3963879545,3934519955,2877555381] (L2a_aux51 45 24877 0 5 0x3a52dd779b5b36ce6d6cdb3842108424c64a528421084135aa6af84210842108421084210841b39b66d4d6a9abe108421084210841b39b66d99cff3e66d6cdb384210841b39b66d6ce6d9b6318c62b 4 8 [181896,178312] L2a_aux161
      ⟨by decide +kernel, by decide +kernel, L2a_aux162, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · exact ((h0 _ e hs).1 rfl).elim⟩

def L2a_aux351 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([926,1883,6010] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 126 32382 0 [3582198686,5942019931,4715779962] (L2a_aux51 126 32382 0 22 0xb0f301093c480c10a03042859df21677c8b3aaa2ceaa6f2769bc9da859df21677c92d6b978606864b21fe4128769420732292d6b9786067f904a192c88769420732280000200000800002000008000020000097a6bdf0acb7c2b2df0acb7c2b2ddeb25424f12c3cc080c10a03042859df21677c5e181a4b5ae864b21fe412876942073225e181a4b5ae7f904a192c8876942073228000020000080000200000800002000007c2b2e5e9af7c2b2df0acb7c2b2ddeb25691729a45caa70b3a4ecd070998209e6e691729a45ca95ef8257be07f78fa09e6e888c362230d7097d5c25f589aa56103677a226de889b9098f62d6fd7a226dd68f5691729a45ca93b3429c2ce70998209e6e888c362230d7097d5c25f589aa56103677a226de889b8b5bf64263d7a226dd68f572a5c9ca9724e88e93a23ad7da5a9721280000200000800002000008000020000077a5e9de97a77a889dea22a9ba99dea22 5 25 [181896,152776,153224,181448] L2a_aux172
      ⟨by decide +kernel, by decide +kernel, L2a_aux173, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · exact ((h0 _ e hs).1 rfl).elim⟩

def L2a_aux352 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([7100] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 7100 7100 0 [5960375228] (L2a_aux51 7100 7100 0 4 0xe88558888888888888b28b88b828b8c6666c8e58852bb8888888886c66c68b828b85e88566cc6688888888b82b588e58888bb28888885885e888888885588e 6 10 [181896,141849,119554,8989,34476,104994,82251,152769,178256,67691,45396,5349] L2a_aux178
      ⟨by decide +kernel, by decide +kernel, L2a_aux179, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · exact ((h0 _ e hs).1 rfl).elim⟩

def L2a_aux353 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([694,1881] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 107 24683 0 [4989649590,2745435993] (L2a_aux51 107 24683 0 17 0x307e8ce4467223649206610330824040512028901447ded3ef6a0901014480a240511f7b4fbda80004000200010000800040002000100008000400020001000080004000200010000800040001c3d13aa484bc37f023b40dc9c80004000200010000800040002000100008000400020001000080004000200010000800040001fde316857f78bfbc5f302f32770f4425e27548dfc06e4e4768200010000800040002000100007f78bfbc62d0afef17993be6060001000080004000200010000742c3bea1df51218885b442da1fe70f9fe7d02434c1fc6101667f9c3e811f3fd0d3080b33f8c1fa091d686f643e6622060fd0472a0418d20c68f464867d433e9fa08dec88eb43e661fa091030 4 19 [181896,178305] L2a_aux190
      ⟨by decide +kernel, by decide +kernel, L2a_aux191, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · exact ((h0 _ e hs).1 rfl).elim⟩

def L2a_aux354 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([762,1916] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 633 15993 0 [5958533882,5942019964] (L2a_aux51 633 15993 0 17 0x388d0fcac4517228bad11cc20280004000200010000800040002890105fe77323b991d4acee64a240417f9dcc8ee64752b3b99200010000800040002000100008ed347699d2f4e97a84233a5e9f959c4684517228bad11cc20282ff51201dcc8ee64752b3b9920bfd448077323b991d4acee64800040002000100008000400023b4d1da674bd3a5ea108ce97a678c33c62a25911cc7fb63fdb1b5c4dae2941d4a0e9fed8fa5c7288b944648cb01a383f5c1fae0001000080004000200010000678c33c622399512c7fb63fdb1ca22e51180d1c91960fd707eb800040002000100008000400020455022a78bd3c5ea13fd0eba7d18be8c5f462fa317268cc9ad72c4b962a2b351599a0913228 5 22 [181896,152776,153224,181448] L2a_aux204
      ⟨by decide +kernel, by decide +kernel, L2a_aux205, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · exact ((h0 _ e hs).1 rfl).elim⟩

def L2a_aux355 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([5941] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 5941 5941 0 [5960374069] (L2a_aux51 5941 5941 0 6 0xd164d3a288208208208208208208208208208a669a8a28a669a8a25b4a284d39a28a269a9a28a269a820820820820820820a1c95c956b1c71c82082082082071c920824a1c7255a571c82492082082082072895695c72c82071c7285a5725 5 10 [181896,181441,152090,151635] L2a_aux217
      ⟨by decide +kernel, by decide +kernel, L2a_aux218, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · exact ((h0 _ e hs).1 rfl).elim⟩

def L2a_aux356 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([122] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 45 2093 0 [3962044538] (L2a_aux51 45 2093 0 17 0x3164ef06b7835ab665e26ef5338000400020001000080004000200010000800040002000100009af8bc55de2aefb4778debe976000100008000400020001000080004000200010000800040001e3c7546b8029adfb6023f0053800040002000100008000400020001000080004000200010000800040002000100008000400024b072d3075533ae35d71aeb8d78f1c014ea8d6b7ed808fc014e0001000080004000200010000800040002000100008000400024b06eaa696983ae35d71aeb8d7921bb5eddaf74e417921bc90dfd67024f8127bfd25fd66feb38000400020001000080004000216470b238591b1e1617df0b237f66409a204d0fecc7f663fb32b24700438021c7cb587f6c32f 6 20 [181896,178312] L2a_aux232
      ⟨by decide +kernel, by decide +kernel, L2a_aux233, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · exact ((h0 _ e hs).1 rfl).elim⟩

def L2a_aux357 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([700] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 700 700 0 [5960368828] (L2a_aux51 700 700 0 13 0x369afdc7ee3921c9086b80040020010008004002001000800400200100080040020010008004002001000800400200100080b405a02cfea7f53fa9de19458423f50ee700080040020010008004002001000800400200100080040020010008004001e293b078a3c51e29000778421328a7737ea4002001000800400200100080040020010008004001e28f149d83c51e290007923f513c7b955c84002001000800400200100080040020010008004001e489e37ea2e4372b00080040020010008004001bd6d5a6ad4632319449 7 19 [181896,178256] L2a_aux263
      ⟨by decide +kernel, by decide +kernel, L2a_aux264, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · exact ((h0 _ e hs).1 rfl).elim⟩

def L2a_aux358 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([106] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 106 106 0 [5960368234] (L2a_aux57 106 106 0 3 9 0x2f2e271405c2e180402010080402010080402010080402010080402010080402010080402010080401b784723ddc6e380402010080402010080402010080402010080401df337c38e18f76db9308f771b8e010080402010077be266e37bc32010080402010090cda6ca972b95e13d81b2209047840e7ac882412070c8633e170b80402010080402070c8633e170b863f1f9007f3fa01008040201008040201008040201008040201008040201008040201008040201007e431f9007f3fa01008040201008040201008040201008040201007f419fcfe80401f8fc86401fcfe80402010080401fcfe833fa0100804020100804020904823e1fcfe7f41a04fa80401fd02833ea01008040200fc8140a01008040201008040200fc8140a12fd7ec0dfafd80402010080402010080402010080402010080402010080402010080402010080401fb097ec0dfafd80402010080402010080402010080402010080401ff057fbfdfeff7ebf613037ebf601008040201007fbfe0aff7fbfe010080402010080c0602fb80c06030180bee030180c0602fb80c06030180bee030180402010080402030180bee0301 3 10 [181896,178305] L2a_aux299
      ⟨by decide +kernel, by decide +kernel, L2a_aux300, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · exact ((h0 _ e hs).1 rfl).elim⟩

def L2a_aux359 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([1880] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 1880 1880 1 [5960370008] (L2a_aux57 1880 1880 1 2 4 0xd999448888888888888888888888888888889d949488888888888888888888888899d449888888888888888888944d998888888888884949d988888844999da888778888888888888888888888888888888a878788888888888888888888888888a778888888888888888888877a888888888888887878a888888877888a 5 8 [181896,8940,145986,120849,69987,34077,153168,178305,117258,41259,66396,5349] L2a_aux319
      ⟨by decide +kernel, by decide +kernel, L2a_aux320, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · have sub : ∀ b ∈ ([1880] : List ℕ), b ∈ ([1880,1884,2012,4060] : List ℕ) := by decide
    exact ⟨sub _ e,(h0 _ e hs).2⟩⟩

def L2a_aux360 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    PLift (∀ b ∈ ([5907] : List ℕ), Shape P b → b ∈ ([1880,1884,2012,4060] : List ℕ) ∧ NoLoops P) := ⟨by
  have h0 := L2a_aux53 hp h 5907 5907 0 [5960374035] (L2a_aux59 9 0x322db6db01b71e804020100804020100804020100804020100804024ae572b024b2c903a9d4c585cf1b7916dc79b6c072c964b2c72b01d52085cf1d4c58040201008040201008040201006db6f231e6db01d50b904f1d4c58040201008040201008040201007cbb1d96c7cb2a010080402010072b95cb3672cd9b6db6db03231e85ba9d4c5904f1d8f97cb29d96c 6 13 [181896,137754,47272,119330,178312,152090,50856,104994] L2a_aux340
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, L2a_aux341, by decide +kernel⟩) (by decide +kernel)
  intro b hb hs
  have e := hb
  · exact ((h0 _ e hs).1 rfl).elim⟩

theorem L2a_aux361 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    Candidate 0 P ∨ Shape P 684 := by
  obtain ⟨b,hb,hs⟩ := L2a_aux48 P
  let masks : List ℕ := [0,1,3,7,15,31,35,36,37,39,44,45,47,60,61,63,102,103,106,107,110,111,120,121,122,123,126,127,238,239,246,247,254,255,510,511,615,616,617,619,623,632,633,635,639,655,656,657,659,662,663,671,684,685,687,691,692,693,694,695,700,701,703,750,751,758,759,760,761,762,763,766,767,920,921,922,923,926,927,954,955,956,957,958,959,1022,1023,1743,1749,1751,1759,1775,1780,1781,1783,1788,1789,1791,1880,1881,1883,1884,1885,1887,1915,1916,1917,1919,2012,2013,2014,2015,2046,2047,4060,4061,4063,4095,5871,5872,5873,5875,5879,5887,5905,5907,5911,5919,5941,5943,5948,5949,5950,5951,6007,6010,6011,6014,6015,6142,6143,6654,6655,7071,7100,7101,7103,7166,7167,8157,8159,8191,15870,15871,16383,32767]
  let covered (i : ℕ) :=
    i ∈ ([] : List ℕ) ∨
    i ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905,656,920,760,662,692,657,684] : List ℕ) ∨
    i ∈ ([103,111,127,239,247,255,511,619,635,687,695,703,750,751,758,763,766,767,955,959,1022,1023,1743,1751,1759,1775,1781,1783,1789,1791,1887,1915,1917,1919,2013,2015,2046,2047,4063,5875,5879,5943,5951,6011,6014,6015,6142,6655,7103,7166,7167,8159,15871,615,623,639,759,921,1780,1788,5872,5873,5911,5919,5948,5949,5950,6654] : List ℕ) ∨
    i ∈ ([31,63,671,927,4095,5887,6143,7071,8191,16383,32767,15,61,126,254,510] : List ℕ) ∨
    i ∈ ([4061,5871,6007,8157,4060,39,47,617,633,655,663,761] : List ℕ) ∨
    i ∈ ([2012] : List ℕ) ∨
    i ∈ ([110,238,246,922,923,954,956,957,958] : List ℕ) ∨
    i ∈ ([107,123,685,691,701,1749,1885] : List ℕ) ∨
    i ∈ ([2014,7101,15870,102] : List ℕ) ∨
    i ∈ ([1884] : List ℕ) ∨
    i ∈ ([45,121,659,693] : List ℕ) ∨
    i ∈ ([926,1883,6010] : List ℕ) ∨
    i ∈ ([7100] : List ℕ) ∨
    i ∈ ([694,1881] : List ℕ) ∨
    i ∈ ([762,1916] : List ℕ) ∨
    i ∈ ([5941] : List ℕ) ∨
    i ∈ ([122] : List ℕ) ∨
    i ∈ ([700] : List ℕ) ∨
    i ∈ ([106] : List ℕ) ∨
    i ∈ ([1880] : List ℕ) ∨
    i ∈ ([5907] : List ℕ)
  have checked : masks.all (fun i => decide (covered i)) = true := by decide +kernel
  have hb' : covered b := of_decide_eq_true (List.all_eq_true.mp checked b hb)
  rcases hb' with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · simp at e
  · exact (L2a_aux54 hp _ e hs)
  · exact (L2a_aux55 hp hs ((L2a_aux342 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux343 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux344 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux345 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux346 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux347 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux348 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux349 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux350 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux351 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux352 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux353 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux354 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux355 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux356 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux357 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux358 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux359 hp h).down _ e hs))
  · exact (L2a_aux55 hp hs ((L2a_aux360 hp h).down _ e hs))

theorem L2a {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    (Candidate 0 P ∨ Shape P 684) ∧
    (Shape P 684 →
      (∀ l, 0 < m.w l → yz (m.t l) ≠ pmatrix (Equiv.refl C)) ∧
      ∃ J : Finset Slot, 1 / 2 ≤ ∑ l ∈ J, m.w l ∧
        ∀ l ∈ J, ∃ p ∈ fivePerms, xz (m.t l) = pmatrix p) := by
  exact ⟨L2a_aux361 hp h,L2a_aux46 hp h⟩

theorem L2b_aux1 {Q : PairTable} (h : Doubly Q) : Doubly (fun i j => Q j i) :=
  ⟨fun i j => h.1 j i, h.2.2, h.2.1⟩

theorem L2b_aux2 {Q : PairTable} (h : Doubly Q) {x y : C} (hxy : 0 < Q x y)
    (r : C) (hr : r ≠ x) : ∃ v, v ≠ y ∧ 0 < Q r v := by
  by_contra! hn
  have one := L2a_aux2 h r y (fun z hz => not_lt.mpr (hn z hz))
  have less := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun i => if r = i then (1 : ℝ) else 0) (g := fun i => Q i y)
    (by intro i _; split; next hi => rw [← hi, one]
        next => exact h.1 i y)
    ⟨x, Finset.mem_univ _, by simpa [hr] using hxy⟩
  simp [h.2.2] at less

theorem L2b_aux3 {Q : PairTable} (h : Doubly Q) {x y : C} (he : Edge Q x y)
    (hx : ∀ z, Edge Q x z → z = y) : 0 < Q x y ∧ 0 < Q y x := by
  have hr := h.2.1 x
  have hc := h.2.2 x
  have eq : Q x y = Q y x := by
    have aux : ∀ z, Q x z - Q z x = if y = z then Q x y - Q y x else 0 := by
      intro z
      by_cases hz : y = z
      · simp [hz]
      rw [if_neg hz]
      by_cases hz' : x = z
      · simp [hz']
      have sub : ¬ 0 < Q x z + Q z x := fun hh => hz (hx z ⟨hz',hh⟩).symm
      linarith [h.1 x z, h.1 z x]
    have su := Finset.sum_congr (s₁ := Finset.univ) rfl fun z _ => aux z
    rw [Finset.sum_sub_distrib, hr, hc, Finset.sum_ite_eq, if_pos (Finset.mem_univ y)] at su
    linarith
  constructor <;> linarith [he.2]

theorem L2b_aux4 {Q : PairTable} (h : Doubly Q) {x y u : C} (_he : Edge Q x y)
    (hx : ∀ z, Edge Q x z → z = y) (hu : Edge Q y u) (hu' : u ≠ x) :
    0 < Q x x := by
  by_contra hn
  have rest (v : C) (hv : v ≠ y) : ¬ 0 < Q x v + Q v x := by
    intro hh
    by_cases hne : x = v
    · rw [← hne] at hh; linarith
    exact hv (hx v ⟨hne, hh⟩)
  have first : ¬ 0 < Q u y := by
    intro h1
    obtain ⟨v,hv,h2⟩ := L2b_aux2 h h1 x hu'.symm
    exact rest v hv (add_pos_of_pos_of_nonneg h2 (h.1 _ _))
  have second : ¬ 0 < Q y u := by
    intro h1
    obtain ⟨v,hv,h2⟩ := L2b_aux2 (L2b_aux1 h) h1 x hu'.symm
    exact rest v hv (add_pos_of_nonneg_of_pos (h.1 _ _) h2)
  linarith [hu.2]

theorem L2b_aux5 {m : Mix} (hw : ∀ l, 0 ≤ m.w l) (hs : ∑ l, m.w l = 1)
    {f : Slot → ℝ} {b : ℝ} (ub : ∀ l, 0 < m.w l → f l ≤ b)
    (avg : ∑ l, m.w l * f l = b) (l : Slot) (hl : 0 < m.w l) : f l = b := by
  by_contra ne
  have lo := (ub l hl).lt_of_ne ne
  have bad := Finset.sum_lt_sum (s := Finset.univ) (f := fun r => m.w r * f r)
    (g := fun r => m.w r * b)
    (by
      intro r _
      rcases (hw r).eq_or_lt with hr | hr
      · rw [← hr, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (ub r hr) hr.le)
    ⟨l, Finset.mem_univ _, mul_lt_mul_of_pos_left lo hl⟩
  rw [avg, ← Finset.sum_mul, hs, one_mul] at bad
  exact (lt_irrefl _ bad)

theorem L2b_aux6 {x : ℕ} (hx : x ≠ 0) : ∃ i, x.testBit i = true := by
  by_contra! h
  apply hx
  exact Nat.eq_of_testBit_eq fun i => by simpa [Nat.zero_testBit] using h i

theorem L2b_aux7 {P : PairTable} (_hp : Doubly P) (p : Perm) (a : ℕ)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ a.testBit (bitIndex i k) = true))
    {i k : C} (hne : i ≠ k) :
    Edge P (p i) (p k) ↔ a.testBit (bitIndex (min i k) (max i k)) = true := by
  rcases lt_or_gt_of_ne hne with hl|hl
  · rw [min_eq_left hl.le,max_eq_right hl.le,hs _ _ hl]
  rw [min_eq_right hl.le,max_eq_left hl.le,← hs _ _ hl]
  exact ⟨L2a_aux3,L2a_aux3⟩

theorem L2b_aux8 {Q : PairTable} (h : Doubly Q) {p : Perm} {z : ℕ} {B : C → C → ℕ}
    (he : ∀ x y, x ≠ y → ((B x y).testBit z = true ↔ Edge Q (p x) (p y)))
    (hd : ∀ x, 0 < Q (p x) (p x) → (B x x).testBit z = true)
    (x y : C) (hy : 0 < Q (p x) (p y)) : (B x y).testBit z = true := by
  by_cases hxy : x = y
  · subst y; exact hd _ hy
  exact (he x y hxy).mpr ⟨p.injective.ne hxy,add_pos_of_pos_of_nonneg hy (h.1 _ _)⟩

theorem L2b_aux9 {Q : PairTable} (h : Doubly Q) (p : Perm) (z u : ℕ) (hu : u.testBit z = true)
    (M : C → C → ℕ) (hm : ∀ x y, 0 < Q (p x) (p y) → (M x y).testBit z = true)
    (x y : C) (hxy : 0 < Q (p x) (p y)) :
    let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
    let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
    let row (r v : C) := ex fun w => if w = v then 0 else M r w
    let col (r v : C) := ex fun w => if w = r then 0 else M w v
    ((al fun r => if r = x then u else row r y) &&&
     (al fun v => if v = y then u else col x v)).testBit z = true := by
  intro ex al row col
  rw [Nat.testBit_and, Bool.and_eq_true]
  constructor
  · apply (L2a_aux9 (fun r => if r = x then u else row r y) z).mpr
    intro r
    split
    · exact hu
    next hn =>
      obtain ⟨s,hs,he⟩ := L2b_aux2 h hxy (p r) (p.injective.ne hn)
      obtain ⟨v,rfl⟩ := p.surjective s
      apply (L2a_aux8 (fun w => if w = y then 0 else M r w) z).mpr
      exact ⟨v, by rw [if_neg (show v ≠ y from fun e => hs (congrArg p e))]; exact hm _ _ he⟩
  apply (L2a_aux9 (fun v => if v = y then u else col x v) z).mpr
  intro v
  split
  · exact hu
  next hn =>
    obtain ⟨s,hs,he⟩ := L2b_aux2 (L2b_aux1 h) hxy (p v) (p.injective.ne hn)
    obtain ⟨r,rfl⟩ := p.surjective s
    apply (L2a_aux8 (fun w => if w = x then 0 else M w v) z).mpr
    exact ⟨r, by rw [if_neg (show r ≠ x from fun e => hs (congrArg p e))]; exact hm _ _ he⟩

theorem L2b_aux10 (f : C → ℝ) (hn : ∀ i, 0 ≤ f i) (h : 0 < ∑ i, f i)
    (p : Perm) (z : ℕ) (g : C → ℕ) (hg : ∀ i, 0 < f (p i) → (g i).testBit z = true) :
    (g 0 ||| g 1 ||| g 2 ||| g 3 ||| g 4 ||| g 5).testBit z = true := by
  obtain ⟨i,-,hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hn i)).mp h
  obtain ⟨k,rfl⟩ := p.surjective i
  exact (L2a_aux8 g z).mpr ⟨k,hg _ hi⟩

theorem L2b_aux11 (w n k i : ℕ) (h : (w ||| (w >>> (n*k))).testBit i = true) :
    ∃ j, j % n = i % n ∧ w.testBit j = true := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
  rcases h with h|h
  · exact ⟨i,rfl,h⟩
  rw [Nat.add_comm (n*k)] at h
  exact ⟨i+n*k,Nat.add_mul_mod_self_left _ _ _,h⟩

theorem L2b_aux12 (w0 n : ℕ) (h :
      let w1 := w0 ||| (w0 >>> (n * 1))
      let w2 := w1 ||| (w1 >>> (n * 2))
      let w3 := w2 ||| (w2 >>> (n * 4))
      let w4 := w3 ||| (w3 >>> (n * 8))
      let w5 := w4 ||| (w4 >>> (n * 16))
      let w6 := w5 ||| (w5 >>> (n * 32))
      let w7 := w6 ||| (w6 >>> (n * 64))
      let w8 := w7 ||| (w7 >>> (n * 128))
      let w9 := w8 ||| (w8 >>> (n * 256))
      let w10 := w9 ||| (w9 >>> (n * 512))
      let w11 := w10 ||| (w10 >>> (n * 1024))
      let w12 := w11 ||| (w11 >>> (n * 2048))
      w12 % 2^n = 2^n-1) (i : ℕ) (hi : i < n) :
    ∃ j, j % n = i ∧ w0.testBit j = true := by
  let w1 := w0 ||| (w0 >>> (n * 1))
  let w2 := w1 ||| (w1 >>> (n * 2))
  let w3 := w2 ||| (w2 >>> (n * 4))
  let w4 := w3 ||| (w3 >>> (n * 8))
  let w5 := w4 ||| (w4 >>> (n * 16))
  let w6 := w5 ||| (w5 >>> (n * 32))
  let w7 := w6 ||| (w6 >>> (n * 64))
  let w8 := w7 ||| (w7 >>> (n * 128))
  let w9 := w8 ||| (w8 >>> (n * 256))
  let w10 := w9 ||| (w9 >>> (n * 512))
  let w11 := w10 ||| (w10 >>> (n * 1024))
  let w12 := w11 ||| (w11 >>> (n * 2048))
  have he : (w12 % 2^n).testBit i = (2^n-1).testBit i :=
    congrArg (fun x : ℕ => x.testBit i) h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and] at he
  obtain ⟨i11,e11,he⟩ := L2b_aux11 w11 n 2048 i he
  obtain ⟨i10,e10,he⟩ := L2b_aux11 w10 n 1024 i11 he
  obtain ⟨i9,e9,he⟩ := L2b_aux11 w9 n 512 i10 he
  obtain ⟨i8,e8,he⟩ := L2b_aux11 w8 n 256 i9 he
  obtain ⟨i7,e7,he⟩ := L2b_aux11 w7 n 128 i8 he
  obtain ⟨i6,e6,he⟩ := L2b_aux11 w6 n 64 i7 he
  obtain ⟨i5,e5,he⟩ := L2b_aux11 w5 n 32 i6 he
  obtain ⟨i4,e4,he⟩ := L2b_aux11 w4 n 16 i5 he
  obtain ⟨i3,e3,he⟩ := L2b_aux11 w3 n 8 i4 he
  obtain ⟨i2,e2,he⟩ := L2b_aux11 w2 n 4 i3 he
  obtain ⟨i1,e1,he⟩ := L2b_aux11 w1 n 2 i2 he
  obtain ⟨i0,e0,he⟩ := L2b_aux11 w0 n 1 i1 he
  exact ⟨i0, by rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, Nat.mod_eq_of_lt hi], he⟩

def L2b_aux13 : C → ℕ := ![2321,
    1961,
    1781,
    1421,
    1241,
    1241]

def L2b_aux14 : C → C → C → ℕ :=
  let G : C → C → ℕ :=
    let e0 : ℕ := 0x180121c580810480601c584121fe03f8019380839397f87e3f800ffe06f5820fe003ff810080785239bd7853a1020c2119cc018021c307c06bc03e00865088d785098e061e0000000187800000001fe001e18001e187f81981f8019f99f801981f8000018198181e19f99f9819819e1e400801801800230600d7f0060005010235fc05010607f55fc1e2c3c404d7415eeb97dfe181877181800c0770c0661c619ef1e3d7e03d0767bfc5014070db58d13c842148d0535084255001a134728e01530118443101861860001820c6198c002198164c112014a4405059800080600022043e004000180043e0000c010f0180fe00400800780200110001170020440117001801801ff8000411081120088011c7000020040081c00400400808780000100
    let e1 : ℕ := 0xaff50534eb8c94db800c45091832a5cba51a32536e040294244937294e316810548a83dd80908c8d720a06a0d83830c0422015b3a6041028d29d28071089726c15814130c2ef50c2ef4030600c188a8b41bab0c2ef4022c0086d0a0c19baa000b418608b08b1e6a000000a60000a88a8861821040d3e461040255f1100289be1000084004101056d3e172ec29fb5dc14febac01a8a1c77a265af1f0b8af4a1c71afd0e2d3d1463b800015d6455591506500929548e2a004901495c0e141890701152028814480a524a5a028650882450030082268900a8111054412c90002a02a8008409501000a5400440020802200a34630000108024004200902200500100e0209842a09222a1d4002a20000000aaa002b6104100002480000002110008950004
    let e2 : ℕ := 0x6090b250101240030b25049019a940fe6cc1182cdf67af48ec7320f57f045236cd2236240a032d435fc32ce020830846ac04140a3c04c99670270c1901432cf014f40141580000005059000015800674065014065567c25803556d76d60425803540003443454076d774e3445247f410040402008808c0492a4f8108100840cb13f00843f91a3efa0d742809602eb7dd66ff5c1438dc44405018dd0180a38af38ffc2f8bc285bcff6280a1893cb928da4240a3488d904243a0000eae8b5082648045219042522448000288b1166080816441b208a02454802826600008044010228906040081002881604200085a5600da10020100e0800012004056080048405600188495606182088808a00480100071c008010028120100100200102380010
    let e3 : ℕ := 0x1800181f80007f806001f807e01fffffffe181800181ffe01f800000007f8607e00000001ffe01fe001fe1fe1e404108001fffe0187f00000f0080007e1e001e01e01fe07e00007e001f8007e001fffffe00000000000007e000001ffe00007e000000001ffe000001ffe001ffe001ffe821087ff8000002001e00020001e000078001e0007ffef181ff9bff00db0001f8737f607f81f87f8007e1f87e1e00001f8001f8781f807fe1fe61999e00619819f20780180c6d800670801fe380200744981e07000380001f8007f80001c000701c38780007900c03266600001fe000000070000001c000070000e0001fffe000000821080000003e00021e000078001e0007ffe000000000120600010c32666000010000001f00000208210f0000000400
    let e4 : ℕ := 0x1555f82639f9183b781022260838813267e6e460ede20202982240c9f998cb904093f206664026262e484380726070c302880398e61814070c17370060222cf93807084861999e61999e00618018660601e67e61999e01818060061e18667e00001861e6066061fe00000001e000066066186108182e1e1840602b0f80602261f800420020808219b77c0d4397b6e83abddd5c00781e38f819a78fe66e1aa0638e7f8db82e8c31ee80000bae22ab88a81a804d0ca3456002481266c01ac064e08222c081840e0078181ec0019e006180c0c0040896480c412108a20d32002010f100802078100201e00001800030003018318e000422200010888008848000078008e0298018060607e0054200000014caad80041040000007000000844224c000040
    let e5 : ℕ := 0x604582264e020e55fc39f8edf01c387f962041204640561047f0e01e10e03891c03f87880584073b632e62e6081041c6603e1786028e0309c0039804470862e62ce498001e18001e0667e199f98181e199e0000006606000187e00001866006007e181800060799e1867e660679e1982086306057e0008180040801804080818b83e2c1f90416afa1d2f82bdb583ca01a6bbf9861c6686659e1b8f8ff41830c000fc3180f82f01ffbb0c2ef4030622c6a929424090d64028a90361c83090d0194888608c1018186181b0618018043001c18612a029482421111154048401f000100018020000602021e0103c000c060c1f020800440002001e01008e002220084805600601807f8009044000892400536800800021000380008200084470000080
    let e6 : ℕ := 0x180007800007f80007ffffff8000000000001fe0001ffffffe0000000000007ffffffffffe00000001ffffe000100c20ffe000000107ff0000000ffff800001fffe00000000001f80001ffff80000000000001f80001ffff80000000000001ffffffffe000000001ffffffffe000000000041f0000000107c00000007ffe000007ffffe0000000136fe0003ffc01c7ff8038f3fdf8000007ffe0001ff8001fff80007fe0007fff807ffe0061e0187807f8782602603c1f002609303c003c007f80f00e007003c01f80001c0000e0003fc00ffc00010600300f03f800007000000038000000ff000003fffff000000000000000041f0000107c00006000007ffffe00000000000000000906010603003f800000000107c00000204007e000000001000
    let e7 : ℕ := 0x1faaaf8a88be2e893ea5688ba24e0604092a18ba24f8a89e2e8805104a2c7068a20054488a07f59580971c15801c0c30800054ae6b8400295703594ab8000e2006a0e3a4bae22abae22ab88aae22a0606aa000bae22ab81aae0a286a22a000bae0a28a606a06a00022a22a00006a000001861082af8023842abe0010eabe0002080004200208082f600eff9dfc0db3dfe036f00007faeb87fae0360b8361ffedb600360df836df8000001e79981e66078001207a1e3c000920190bde005c02003cc8120290140c22c3436d8003600c001b06c18001200700300e19e004920001164801020b0024202c9022321046110600000000000089200002248001228008920122828600e098aaa0001e00000000005b96e0820842100000000000008944b0002
    let e8 : ℕ := 0x1ffff8000007fffff80000000000000000001fffffe00000000000000000007ffffffffffffffffffe000000001ff03f0000000001f8000000000fffffffffe000000000000001fffffe000000000000000001fffffe000000000000000001fffffffffffffffffe00000000000000000007e000000001f8000000007ffffffff800000000000003f000003ffffe07ffffc0fc0000000007ffffffe000001fffffff8000007fffff8000007e001f8007ff803803803fe00038103f400040007fff0070000003ffe00000e0000700003ffff00000003801c00ffc00000380000001c0000000fffffffc0000000000000000000007e000001f8000007fffff8000000000000000000000103800381c0fc00000000001f80000004081f80000000002000
    let e9 : ℕ := 0x1ffffffffff80000000000000000000000001fffffffffffffffffffffffff80000000000000000000000000001fffc00000000001fffffffffff0000000000000000001fffffe000000000000000000000001fffffffffffffffffffffffe000000000000000000000000000000000001f80000000001ffffffffff80000000000000000000001c77ffffc0000007ffffff0001fffffff80000000000001fffffffffffff80000000001f80001ffff80001c003ffc00001c011c780007fff80000070007ffc00000007000007ffffc00000000001c001fff00000001c00000001ffffffff0000000000000000000000000001f80000001fffffff800000000000000000000000000011c001c01ff000000000007e0000000080fe000000000004000
    let e10 : ℕ := 0x1fffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000001ffffffffffffffe000000000000000000000000000001fffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000001fffffffffffe000000000000000000000000000000001f87fffffffffff80000000001ffffffffffffffffffffe000000000000000000000001fffffe000000001fffc0000000e001e07ffff80000000007fff800000000007fffff80000000000000001fffe00000000001ffffffffe000000000000000000000000000000000001ffffffffe000000000000000000000000000000000001e0001ffe000000000001f8000000000ff00000000000008000
    let e11 : ℕ := 0x600041060105c70180106071c1fffc000184171c04180181c7fff00007065c71fffc0001ff1f9f9dc1c19f9dc203084191f00180420cf8008c07c007199f111819f1f0000000061e00000061e01fe0001e00061e00000061fe0001e01e01861fe0001fe1fe1fe1e01e01e01fe1fe1fe00100460060004018011800180199fe04460019fe07f80ad81e053c0beb2f815f65afee06061806061e71d8071d981871e7601c6771c67ff9dde0141585059567d611411122b4b01144a801c10381706e2d011808c22618618000604018023036c023667084402808a8055e00010180000400c0008093e0000c0009f001f001ff00000100478004011e0000180044780018006001ffe000000484108442200101f800000080210e00081001000f800000200
    let e12 : ℕ := 0x1a2c450b30460bfab4ebd36ed45cbc85c0404903205094130aa43f1a819490a53c932612032a0cdec5a8d780104163980272ce1882503260a0158a11815853a972125014065014070db5c36d6343414ef400000108d101341806000c1908106d00a3440008b0ef4c19cba8b19f3422082948112c5e0210040022040500042614fc897e202099cdf60d42d6f6eec1402c99fef20e30b889af0ae77f1eb4145000717460702d586beee92576a0498452744d0c501213a2050c602f610034b082a30432022842488aa016d060022090404a241c540512428220888aa02405420c00100420020040810408d0051a44010d1a06082000048008040384020980802420050154224855506048240004514004004da200008404810002080020021260008
    let e13 : ℕ := 0x18004114042b0d00c01142c3460a3571e610ac341018050b1308dc758a9ab2c4b03c5ddf8f5f5fa2c2a75fb6040c210653804141103982240a4c050e66ae48146af2e00000001415800001416401599815801415800001401659816416451401659959f59f59e15816419559f65f95e004021040110100110808400506651f920210691fc47e5b801b28357769836bbd35f7e0141450111358f6500f661428f5d8a039d8e39ffd777e00a0a62826a9fae08a084856a7008a258001680548b5d1a804502289505511000051004410a2d3012998e424018085402a1e0001008800040104008491418011004882c80ac00ad6c004010170100405c00001811017000180061570181860242104241200100007e0000200841240204004001003c00020
    let e14 : ℕ := 0x600067e0006060007ffe0007ffe00000000001fe01fe00001fffffffff8007f8000000001ffffe001fe001ffe080830fe1e0000008400ffff00080007fe001e001ffe01f8000000000000007fffe00000000007e001f8007ffffffe000001f80000001ffe000001ffe000001fffffe0010000f8000000843ffe00004001e0000780001ffff8000ce81ffe0003f03ffe6036cbfa07ffe000001f800007fe1fe07e007e1ff87e00787fe1f8001e0667e6066701821e0318e10188c83a0003fc00788e0e000f0038007e000380001fe000380e03f80021800f00c38780000e00000007f8000000e0000380000ffffe00000000010000f800084200005e0000780001ffff80000000000008218021800c387800000040003e00001001041f00000000800
    ![![0, e7, e1, e12, e2, e13], ![e7, 0, e4, e5, e0, e11], ![e1, e4, 0, e3, e14, e6], ![e12, e5, e3, 0, e8, e9], ![e2, e0, e14, e8, 0, e10], ![e13, e11, e6, e9, e10, 0]]
  let K : C → ℕ := ![0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x1ffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]
  fun j i k => if i = k then K j else G i k % 2 ^ L2b_aux13 j

-- The nine contiguous parts are relabelled separately. Every stage
-- uses whole parts, with a constant permission for loops in each.
def L2b_aux15 : Fin 9 → ℕ := ![0,121,561,856,901,1241,1421,1781,1961]
def L2b_aux16 : Fin 9 → ℕ := ![121,440,295,45,340,180,360,180,360]
def L2b_aux17 (j : C) (t : Fin 9) (x y : C) : ℕ :=
  (L2b_aux14 j x y / 2^L2b_aux15 t) % 2^L2b_aux16 t
def L2b_aux18 := L2b_aux17 0

theorem L2b_aux19 (r : ℕ) (hr : r < 2321) :
    ∃ t : Fin 9, L2b_aux15 t ≤ r ∧ r < L2b_aux15 t + L2b_aux16 t := by
  by_cases h0 : r < 121
  · exact ⟨0, (by omega : 0 ≤ r), h0⟩
  by_cases h1 : r < 561
  · exact ⟨1, (by omega : 121 ≤ r), h1⟩
  by_cases h2 : r < 856
  · exact ⟨2, (by omega : 561 ≤ r), h2⟩
  by_cases h3 : r < 901
  · exact ⟨3, (by omega : 856 ≤ r), h3⟩
  by_cases h4 : r < 1241
  · exact ⟨4, (by omega : 901 ≤ r), h4⟩
  by_cases h5 : r < 1421
  · exact ⟨5, (by omega : 1241 ≤ r), h5⟩
  by_cases h6 : r < 1781
  · exact ⟨6, (by omega : 1421 ≤ r), h6⟩
  by_cases h7 : r < 1961
  · exact ⟨7, (by omega : 1781 ≤ r), h7⟩
  exact ⟨8, (by omega : 1961 ≤ r), hr⟩

theorem L2b_aux20 : ∀ (j : C) (t : Fin 9), L2b_aux15 t < L2b_aux13 j →
    L2b_aux15 t + L2b_aux16 t ≤ L2b_aux13 j ∧
    (∀ x y, x ≠ y → L2b_aux17 j t x y = L2b_aux18 t x y) ∧
    ((∀ x, L2b_aux17 j t x x = 0) ∨
      (∀ x, L2b_aux17 j t x x = 2^L2b_aux16 t - 1)) := by decide +kernel

theorem L2b_aux21 (j : C) (t : Fin 9) (x y : C) (r : ℕ) (hr : r < L2b_aux16 t) :
    (L2b_aux14 j x y).testBit (r + L2b_aux15 t) = (L2b_aux17 j t x y).testBit r := by
  rw [L2b_aux17, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
    Nat.testBit_div_two_pow]

def L2b_aux22 (j : Fin 9) (i k : C) : ℕ :=
  let n := L2b_aux16 j
  let m := n * (n+1)
  let u := 2^m - 1
  let B (x y : C) := L2b_aux18 j x y * (u / (2^n - 1))
  let D (x y : C) := L2b_aux18 j x y * (u / (2^(n+1) - 1))
  let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
  let q := Equiv.swap i k
  let w0 := u &&& ((u / (2^(n+1)-1)) * (2^n-1)) &&&
    al (fun x => al fun y => u ^^^ (B x y ^^^ D (q x) (q y)))
  let w1 := w0 ||| (w0 >>> (n * 1))
  let w2 := w1 ||| (w1 >>> (n * 2))
  let w3 := w2 ||| (w2 >>> (n * 4))
  let w4 := w3 ||| (w3 >>> (n * 8))
  let w5 := w4 ||| (w4 >>> (n * 16))
  let w6 := w5 ||| (w5 >>> (n * 32))
  let w7 := w6 ||| (w6 >>> (n * 64))
  let w8 := w7 ||| (w7 >>> (n * 128))
  let w9 := w8 ||| (w8 >>> (n * 256))
  let w10 := w9 ||| (w9 >>> (n * 512))
  let w11 := w10 ||| (w10 >>> (n * 1024))
  let w12 := w11 ||| (w11 >>> (n * 2048))
  w12 % 2^n

def L2b_aux23 (j : Fin 9) : Bool :=
  let n := L2b_aux16 j
  let m := n * (n+1)
  let u := 2^m - 1
  let B (x y : C) := L2b_aux18 j x y * (u / (2^n - 1))
  let D (x y : C) := L2b_aux18 j x y * (u / (2^(n+1) - 1))
  decide (0 < n ∧ (∀ x y, B x y % 2^n = L2b_aux18 j x y ∧ B x y / 2^n = B x y % 2^(m-n) ∧
    D x y % 2^(n+1) = L2b_aux18 j x y ∧ D x y / 2^(n+1) = D x y % 2^(m-(n+1))))


theorem L2b_aux24 {P : C → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ x, P x := by
  intro x
  fin_cases x <;> assumption

theorem L2b_aux25 {P : Fin 9 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) :
    ∀ x, P x := by
  intro x
  fin_cases x <;> assumption

def L2b_aux26 : PLift (L2b_aux23 0 = true) := ⟨by decide +kernel⟩
def L2b_aux27 : PLift (∀ k : C, 0 < k → L2b_aux22 0 0 k = 2^L2b_aux16 0-1) := ⟨by decide +kernel⟩
def L2b_aux28 : PLift (∀ k : C, 1 < k → L2b_aux22 0 1 k = 2^L2b_aux16 0-1) := ⟨by decide +kernel⟩
def L2b_aux29 : PLift (∀ k : C, 2 < k → L2b_aux22 0 2 k = 2^L2b_aux16 0-1) := ⟨by decide +kernel⟩
def L2b_aux30 : PLift (∀ k : C, 3 < k → L2b_aux22 0 3 k = 2^L2b_aux16 0-1) := ⟨by decide +kernel⟩
def L2b_aux31 : PLift (∀ k : C, 4 < k → L2b_aux22 0 4 k = 2^L2b_aux16 0-1) := ⟨by decide +kernel⟩
def L2b_aux32 : PLift (∀ k : C, 5 < k → L2b_aux22 0 5 k = 2^L2b_aux16 0-1) := ⟨by decide +kernel⟩
def L2b_aux33 : PLift (L2b_aux23 1 = true) := ⟨by decide +kernel⟩
def L2b_aux34 : PLift (∀ k : C, 0 < k → L2b_aux22 1 0 k = 2^L2b_aux16 1-1) := ⟨by decide +kernel⟩
def L2b_aux35 : PLift (∀ k : C, 1 < k → L2b_aux22 1 1 k = 2^L2b_aux16 1-1) := ⟨by decide +kernel⟩
def L2b_aux36 : PLift (∀ k : C, 2 < k → L2b_aux22 1 2 k = 2^L2b_aux16 1-1) := ⟨by decide +kernel⟩
def L2b_aux37 : PLift (∀ k : C, 3 < k → L2b_aux22 1 3 k = 2^L2b_aux16 1-1) := ⟨by decide +kernel⟩
def L2b_aux38 : PLift (∀ k : C, 4 < k → L2b_aux22 1 4 k = 2^L2b_aux16 1-1) := ⟨by decide +kernel⟩
def L2b_aux39 : PLift (∀ k : C, 5 < k → L2b_aux22 1 5 k = 2^L2b_aux16 1-1) := ⟨by decide +kernel⟩
def L2b_aux40 : PLift (L2b_aux23 2 = true) := ⟨by decide +kernel⟩
def L2b_aux41 : PLift (∀ k : C, 0 < k → L2b_aux22 2 0 k = 2^L2b_aux16 2-1) := ⟨by decide +kernel⟩
def L2b_aux42 : PLift (∀ k : C, 1 < k → L2b_aux22 2 1 k = 2^L2b_aux16 2-1) := ⟨by decide +kernel⟩
def L2b_aux43 : PLift (∀ k : C, 2 < k → L2b_aux22 2 2 k = 2^L2b_aux16 2-1) := ⟨by decide +kernel⟩
def L2b_aux44 : PLift (∀ k : C, 3 < k → L2b_aux22 2 3 k = 2^L2b_aux16 2-1) := ⟨by decide +kernel⟩
def L2b_aux45 : PLift (∀ k : C, 4 < k → L2b_aux22 2 4 k = 2^L2b_aux16 2-1) := ⟨by decide +kernel⟩
def L2b_aux46 : PLift (∀ k : C, 5 < k → L2b_aux22 2 5 k = 2^L2b_aux16 2-1) := ⟨by decide +kernel⟩
def L2b_aux47 : PLift (L2b_aux23 3 = true) := ⟨by decide +kernel⟩
def L2b_aux48 : PLift (∀ k : C, 0 < k → L2b_aux22 3 0 k = 2^L2b_aux16 3-1) := ⟨by decide +kernel⟩
def L2b_aux49 : PLift (∀ k : C, 1 < k → L2b_aux22 3 1 k = 2^L2b_aux16 3-1) := ⟨by decide +kernel⟩
def L2b_aux50 : PLift (∀ k : C, 2 < k → L2b_aux22 3 2 k = 2^L2b_aux16 3-1) := ⟨by decide +kernel⟩
def L2b_aux51 : PLift (∀ k : C, 3 < k → L2b_aux22 3 3 k = 2^L2b_aux16 3-1) := ⟨by decide +kernel⟩
def L2b_aux52 : PLift (∀ k : C, 4 < k → L2b_aux22 3 4 k = 2^L2b_aux16 3-1) := ⟨by decide +kernel⟩
def L2b_aux53 : PLift (∀ k : C, 5 < k → L2b_aux22 3 5 k = 2^L2b_aux16 3-1) := ⟨by decide +kernel⟩
def L2b_aux54 : PLift (L2b_aux23 4 = true) := ⟨by decide +kernel⟩
def L2b_aux55 : PLift (∀ k : C, 0 < k → L2b_aux22 4 0 k = 2^L2b_aux16 4-1) := ⟨by decide +kernel⟩
def L2b_aux56 : PLift (∀ k : C, 1 < k → L2b_aux22 4 1 k = 2^L2b_aux16 4-1) := ⟨by decide +kernel⟩
def L2b_aux57 : PLift (∀ k : C, 2 < k → L2b_aux22 4 2 k = 2^L2b_aux16 4-1) := ⟨by decide +kernel⟩
def L2b_aux58 : PLift (∀ k : C, 3 < k → L2b_aux22 4 3 k = 2^L2b_aux16 4-1) := ⟨by decide +kernel⟩
def L2b_aux59 : PLift (∀ k : C, 4 < k → L2b_aux22 4 4 k = 2^L2b_aux16 4-1) := ⟨by decide +kernel⟩
def L2b_aux60 : PLift (∀ k : C, 5 < k → L2b_aux22 4 5 k = 2^L2b_aux16 4-1) := ⟨by decide +kernel⟩
def L2b_aux61 : PLift (L2b_aux23 5 = true) := ⟨by decide +kernel⟩
def L2b_aux62 : PLift (∀ k : C, 0 < k → L2b_aux22 5 0 k = 2^L2b_aux16 5-1) := ⟨by decide +kernel⟩
def L2b_aux63 : PLift (∀ k : C, 1 < k → L2b_aux22 5 1 k = 2^L2b_aux16 5-1) := ⟨by decide +kernel⟩
def L2b_aux64 : PLift (∀ k : C, 2 < k → L2b_aux22 5 2 k = 2^L2b_aux16 5-1) := ⟨by decide +kernel⟩
def L2b_aux65 : PLift (∀ k : C, 3 < k → L2b_aux22 5 3 k = 2^L2b_aux16 5-1) := ⟨by decide +kernel⟩
def L2b_aux66 : PLift (∀ k : C, 4 < k → L2b_aux22 5 4 k = 2^L2b_aux16 5-1) := ⟨by decide +kernel⟩
def L2b_aux67 : PLift (∀ k : C, 5 < k → L2b_aux22 5 5 k = 2^L2b_aux16 5-1) := ⟨by decide +kernel⟩
def L2b_aux68 : PLift (L2b_aux23 6 = true) := ⟨by decide +kernel⟩
def L2b_aux69 : PLift (∀ k : C, 0 < k → L2b_aux22 6 0 k = 2^L2b_aux16 6-1) := ⟨by decide +kernel⟩
def L2b_aux70 : PLift (∀ k : C, 1 < k → L2b_aux22 6 1 k = 2^L2b_aux16 6-1) := ⟨by decide +kernel⟩
def L2b_aux71 : PLift (∀ k : C, 2 < k → L2b_aux22 6 2 k = 2^L2b_aux16 6-1) := ⟨by decide +kernel⟩
def L2b_aux72 : PLift (∀ k : C, 3 < k → L2b_aux22 6 3 k = 2^L2b_aux16 6-1) := ⟨by decide +kernel⟩
def L2b_aux73 : PLift (∀ k : C, 4 < k → L2b_aux22 6 4 k = 2^L2b_aux16 6-1) := ⟨by decide +kernel⟩
def L2b_aux74 : PLift (∀ k : C, 5 < k → L2b_aux22 6 5 k = 2^L2b_aux16 6-1) := ⟨by decide +kernel⟩
def L2b_aux75 : PLift (L2b_aux23 7 = true) := ⟨by decide +kernel⟩
def L2b_aux76 : PLift (∀ k : C, 0 < k → L2b_aux22 7 0 k = 2^L2b_aux16 7-1) := ⟨by decide +kernel⟩
def L2b_aux77 : PLift (∀ k : C, 1 < k → L2b_aux22 7 1 k = 2^L2b_aux16 7-1) := ⟨by decide +kernel⟩
def L2b_aux78 : PLift (∀ k : C, 2 < k → L2b_aux22 7 2 k = 2^L2b_aux16 7-1) := ⟨by decide +kernel⟩
def L2b_aux79 : PLift (∀ k : C, 3 < k → L2b_aux22 7 3 k = 2^L2b_aux16 7-1) := ⟨by decide +kernel⟩
def L2b_aux80 : PLift (∀ k : C, 4 < k → L2b_aux22 7 4 k = 2^L2b_aux16 7-1) := ⟨by decide +kernel⟩
def L2b_aux81 : PLift (∀ k : C, 5 < k → L2b_aux22 7 5 k = 2^L2b_aux16 7-1) := ⟨by decide +kernel⟩
def L2b_aux82 : PLift (L2b_aux23 8 = true) := ⟨by decide +kernel⟩
def L2b_aux83 : PLift (∀ k : C, 0 < k → L2b_aux22 8 0 k = 2^L2b_aux16 8-1) := ⟨by decide +kernel⟩
def L2b_aux84 : PLift (∀ k : C, 1 < k → L2b_aux22 8 1 k = 2^L2b_aux16 8-1) := ⟨by decide +kernel⟩
def L2b_aux85 : PLift (∀ k : C, 2 < k → L2b_aux22 8 2 k = 2^L2b_aux16 8-1) := ⟨by decide +kernel⟩
def L2b_aux86 : PLift (∀ k : C, 3 < k → L2b_aux22 8 3 k = 2^L2b_aux16 8-1) := ⟨by decide +kernel⟩
def L2b_aux87 : PLift (∀ k : C, 4 < k → L2b_aux22 8 4 k = 2^L2b_aux16 8-1) := ⟨by decide +kernel⟩
def L2b_aux88 : PLift (∀ k : C, 5 < k → L2b_aux22 8 5 k = 2^L2b_aux16 8-1) := ⟨by decide +kernel⟩

theorem L2b_aux89 : ∀ (j : Fin 9) (i k : C), i < k → L2b_aux22 j i k = 2^L2b_aux16 j-1 := by
  apply L2b_aux25 <;> apply L2b_aux24
  · exact L2b_aux27.down
  · exact L2b_aux28.down
  · exact L2b_aux29.down
  · exact L2b_aux30.down
  · exact L2b_aux31.down
  · exact L2b_aux32.down
  · exact L2b_aux34.down
  · exact L2b_aux35.down
  · exact L2b_aux36.down
  · exact L2b_aux37.down
  · exact L2b_aux38.down
  · exact L2b_aux39.down
  · exact L2b_aux41.down
  · exact L2b_aux42.down
  · exact L2b_aux43.down
  · exact L2b_aux44.down
  · exact L2b_aux45.down
  · exact L2b_aux46.down
  · exact L2b_aux48.down
  · exact L2b_aux49.down
  · exact L2b_aux50.down
  · exact L2b_aux51.down
  · exact L2b_aux52.down
  · exact L2b_aux53.down
  · exact L2b_aux55.down
  · exact L2b_aux56.down
  · exact L2b_aux57.down
  · exact L2b_aux58.down
  · exact L2b_aux59.down
  · exact L2b_aux60.down
  · exact L2b_aux62.down
  · exact L2b_aux63.down
  · exact L2b_aux64.down
  · exact L2b_aux65.down
  · exact L2b_aux66.down
  · exact L2b_aux67.down
  · exact L2b_aux69.down
  · exact L2b_aux70.down
  · exact L2b_aux71.down
  · exact L2b_aux72.down
  · exact L2b_aux73.down
  · exact L2b_aux74.down
  · exact L2b_aux76.down
  · exact L2b_aux77.down
  · exact L2b_aux78.down
  · exact L2b_aux79.down
  · exact L2b_aux80.down
  · exact L2b_aux81.down
  · exact L2b_aux83.down
  · exact L2b_aux84.down
  · exact L2b_aux85.down
  · exact L2b_aux86.down
  · exact L2b_aux87.down
  · exact L2b_aux88.down

theorem L2b_aux90 (t : Fin 9) (v w : C) (hvw : v < w) (a : ℕ) (ha : a < L2b_aux16 t) :
    ∃ b, b < L2b_aux16 t ∧ ∀ x y, (L2b_aux18 t (Equiv.swap v w x) (Equiv.swap v w y)).testBit b =
      (L2b_aux18 t x y).testBit a := by
  have good : ∀ j : Fin 9,
      let n := L2b_aux16 j
      let m := n * (n+1)
      let u := 2^m - 1
      let B (x y : C) := L2b_aux18 j x y * (u / (2^n - 1))
      let D (x y : C) := L2b_aux18 j x y * (u / (2^(n+1) - 1))
      let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
      (0 < n ∧ (∀ x y, B x y % 2^n = L2b_aux18 j x y ∧ B x y / 2^n = B x y % 2^(m-n) ∧
        D x y % 2^(n+1) = L2b_aux18 j x y ∧ D x y / 2^(n+1) = D x y % 2^(m-(n+1)))) ∧
      ∀ i k : C, i < k →
      L2b_aux22 j i k = 2^n-1 := by
    intro j
    refine ⟨?_, ?_⟩
    · suffices hh : L2b_aux23 j = true from of_decide_eq_true hh
      revert j
      apply L2b_aux25
      · exact L2b_aux26.down
      · exact L2b_aux33.down
      · exact L2b_aux40.down
      · exact L2b_aux47.down
      · exact L2b_aux54.down
      · exact L2b_aux61.down
      · exact L2b_aux68.down
      · exact L2b_aux75.down
      · exact L2b_aux82.down
    exact L2b_aux89 j
  have localSwap (j : Fin 9) (i k : C) (hik : i < k) (r : ℕ) (hr : r < L2b_aux16 j) :
      ∃ s, s < L2b_aux16 j ∧ ∀ x y, (L2b_aux18 j (Equiv.swap i k x) (Equiv.swap i k y)).testBit s =
        (L2b_aux18 j x y).testBit r := by
    let n := L2b_aux16 j
    let m := n * (n+1)
    let u := 2^m - 1
    let B (x y : C) := L2b_aux18 j x y * (u / (2^n - 1))
    let D (x y : C) := L2b_aux18 j x y * (u / (2^(n+1) - 1))
    let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
    let q := Equiv.swap i k
    let w0 := u &&& ((u / (2^(n+1)-1)) * (2^n-1)) &&&
        al (fun x => al fun y => u ^^^ (B x y ^^^ D (q x) (q y)))
    obtain ⟨z,hzr,hz⟩ := L2b_aux12 w0 n ((good j).2 i k hik) r hr
    unfold w0 at hz
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true] at hz
    obtain ⟨⟨hu,hd⟩,hw⟩ := hz
    have hmz : z < m := by simpa [u, Nat.testBit_two_pow_sub_one] using hu
    have hn : 0 < n := (good j).1.1
    have hm : n+1 ≤ m := by unfold m; rw [Nat.mul_succ]; nlinarith
    have hs : z % (n+1) < n := by
      have h00 : (u / (2^(n+1)-1)) * (2^n-1) % 2^(n+1) = 2^n-1 ∧
          (u / (2^(n+1)-1)) * (2^n-1) / 2^(n+1) =
          (u / (2^(n+1)-1)) * (2^n-1) % 2^(m-(n+1)) := by
        have facts : ∀ j : Fin 9, let n := L2b_aux16 j; let m := n * (n+1); let u := 2^m-1
          (u / (2^(n+1)-1)) * (2^n-1) % 2^(n+1) = 2^n-1 ∧
          (u / (2^(n+1)-1)) * (2^n-1) / 2^(n+1) =
          (u / (2^(n+1)-1)) * (2^n-1) % 2^(m-(n+1)) := by decide +kernel
        exact facts j
      rw [L2a_aux7 (by omega : 0 < n+1) hm h00.1 h00.2 z hmz,
        Nat.testBit_two_pow_sub_one] at hd
      exact of_decide_eq_true hd
    refine ⟨_,hs,?_⟩
    have all6 (f : C → ℕ) : (al f).testBit z = true ↔ ∀ v, (f v).testBit z = true :=
      L2a_aux9 f z
    intro x y
    have hw₁ := (all6 (fun x => al fun y => u ^^^ (B x y ^^^ D (q x) (q y)))).mp hw x
    have hw := (all6 (fun y => u ^^^ (B x y ^^^ D (q x) (q y)))).mp hw₁ y
    have h1 := (good j).1.2 x y
    have h2 := (good j).1.2 (q x) (q y)
    rw [Nat.testBit_xor, hu, Nat.testBit_xor, Bool.true_xor,
      L2a_aux7 (B := B x y) hn (show n ≤ m by omega) h1.1 h1.2.1 z hmz, hzr,
      L2a_aux7 (B := D (q x) (q y)) (by omega : 0 < n+1) hm h2.2.2.1 h2.2.2.2 z hmz] at hw
    change (L2b_aux18 j (q x) (q y)).testBit (z % (n+1)) = (L2b_aux18 j x y).testBit r
    revert hw
    generalize (L2b_aux18 j x y).testBit r = b
    generalize (L2b_aux18 j (q x) (q y)).testBit (z % (n+1)) = c
    cases b <;> cases c <;> decide
  exact localSwap t v w hvw a ha

theorem L2b_aux91 (j i k : C) (hik : i < k) (r : ℕ) (hr : r < L2b_aux13 j) :
    ∃ s, s < L2b_aux13 j ∧ ∀ x y, (L2b_aux14 j (Equiv.swap i k x) (Equiv.swap i k y)).testBit s =
      (L2b_aux14 j x y).testBit r := by
  have mx : ∀ q, L2b_aux13 q ≤ 2321 := by decide
  obtain ⟨t,lo,hi⟩ := L2b_aux19 r (lt_of_lt_of_le hr (mx _))
  obtain ⟨hs,hrw,hd⟩ := L2b_aux20 j t (lt_of_le_of_lt lo hr)
  let a := r - L2b_aux15 t
  have ha : a < L2b_aux16 t := by unfold a; omega
  obtain ⟨b,hb,he⟩ := L2b_aux90 t i k hik a ha
  refine ⟨b + L2b_aux15 t, by omega, ?_⟩
  intro x y
  rw [show r = a + L2b_aux15 t from (Nat.sub_add_cancel lo).symm,
    L2b_aux21 _ _ _ _ _ hb, L2b_aux21 _ _ _ _ _ ha]
  by_cases hne : x = y
  · subst y
    rcases hd with hd | hd
    · rw [hd, hd, Nat.zero_testBit, Nat.zero_testBit]
    rw [hd, hd, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
      decide_eq_true ha, decide_eq_true hb]
  rw [hrw _ _ ((Equiv.swap i k).injective.ne hne), hrw _ _ hne]
  exact he x y

theorem L2b_aux92 :
  ∀ (j : C) {Q : PairTable} (p : Perm), Candidate j.val Q → ∃ r, r < L2b_aux13 j ∧
    (∀ x y, x ≠ y → ((L2b_aux14 j x y).testBit r = true ↔ Edge Q (p x) (p y))) ∧
    (∀ x, 0 < Q (p x) (p x) → (L2b_aux14 j x x).testBit r = true) := by
  let codes (j : C) := ([0,1,3,36,7,35,37,44,60,120,616,632,5905,656,920,1880,1884,2012,4060] : List ℕ) ++
    (if j.val < 1 then [760] else []) ++ (if j.val < 2 then [662] else []) ++
    (if j.val < 3 then [692] else []) ++ (if j.val < 4 then [657] else [])
  let may (j : C) (a : ℕ) := decide (a ∉ ([1880,1884,2012,4060] : List ℕ) ∧ (a = 920 → j.val < 5))
  have changeLabels (j : C) (p : Perm) (r : ℕ) (hr : r < L2b_aux13 j) :
      ∃ s, s < L2b_aux13 j ∧ ∀ x y, (L2b_aux14 j (p x) (p y)).testBit s = (L2b_aux14 j x y).testBit r := by
    induction p using Equiv.Perm.swap_induction_on with
    | one => exact ⟨r,hr,fun _ _ => rfl⟩
    | swap_mul f i k ne ih =>
      obtain ⟨b,hb,eq⟩ := ih
      have tr : ∃ c, c < L2b_aux13 j ∧ ∀ x y, (L2b_aux14 j (Equiv.swap i k x) (Equiv.swap i k y)).testBit c =
          (L2b_aux14 j x y).testBit b := by
        rcases lt_or_gt_of_ne ne with h|h
        · exact L2b_aux91 j _ _ h _ hb
        rw [Equiv.swap_comm]; exact L2b_aux91 j _ _ h _ hb
      obtain ⟨c,hc,eq'⟩ := tr
      exact ⟨c,hc,fun x y => (eq' (f x) (f y)).trans (eq x y)⟩
  have complete : ∀ j : C, ∀ a ∈ codes j,
      let full := 2^L2b_aux13 j - 1
      let pick (b : ℕ) (x y : C) :=
        if a.testBit b then L2b_aux14 j x y else full ^^^ L2b_aux14 j x y
      (full &&& (if may j a then L2b_aux14 j 0 0 else full) &&&
        pick 0 0 1 &&&
        pick 1 0 2 &&&
        pick 2 0 3 &&&
        pick 3 0 4 &&&
        pick 4 0 5 &&&
        pick 5 1 2 &&&
        pick 6 1 3 &&&
        pick 7 1 4 &&&
        pick 8 1 5 &&&
        pick 9 2 3 &&&
        pick 10 2 4 &&&
        pick 11 2 5 &&&
        pick 12 3 4 &&&
        pick 13 3 5 &&&
        pick 14 4 5) ≠ 0 := by
    decide +kernel
  have sy : ∀ j x y, L2b_aux14 j x y = L2b_aux14 j y x := by decide +kernel
  intro j Q p hp
  have cod : ∃ a ∈ codes j, Shape Q a ∧ (may j a = false → NoLoops Q) := by
    rcases hp.2 with ⟨a,ha,hs⟩ | ⟨hs,-⟩ | ⟨hs,hn⟩ | ⟨⟨a,ha,hs⟩,hn⟩ |
      ⟨hj,hs⟩ | ⟨hj,hs⟩ | ⟨hj,hs⟩ | ⟨hj,hs⟩
    · have hh : ∀ j : C, ∀ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905] : List ℕ),
          a ∈ codes j ∧ may j a = true := by decide +kernel
      exact ⟨a,(hh j a ha).1,hs,by simp [(hh j a ha).2]⟩
    · exact ⟨656, by simp [codes],hs,by simp [may]⟩
    · refine ⟨920, by simp [codes],hs,fun e => hn ?_⟩
      by_contra! h
      simp [may,h] at e
    · have hh : ∀ j : C, ∀ a ∈ ([1880,1884,2012,4060] : List ℕ), a ∈ codes j := by
        decide +kernel
      exact ⟨a,hh j a ha,hs,fun _ => hn⟩
    · exact ⟨760,by simp [codes]; omega,hs,by simp [may]⟩
    · exact ⟨662,by simp [codes]; omega,hs,by simp [may]⟩
    · exact ⟨692,by simp [codes,hj],hs,by simp [may]⟩
    · exact ⟨657,by simp [codes,hj],hs,by simp [may]⟩
  obtain ⟨a,ha,⟨q,hq⟩,hn⟩ := cod
  let g := q.trans p.symm
  have hh := complete j a ha
  obtain ⟨r,hr⟩ := L2b_aux6 hh
  let full := 2^L2b_aux13 j - 1
  let pick (b : ℕ) (x y : C) :=
    if a.testBit b then L2b_aux14 j x y else full ^^^ L2b_aux14 j x y
  simp only [Nat.testBit_and, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu,hd⟩,e01⟩,e02⟩,e03⟩,e04⟩,e05⟩,e12⟩,e13⟩,e14⟩,e15⟩,e23⟩,e24⟩,e25⟩,e34⟩,e35⟩,e45⟩ := hr
  have chosen : ∀ i k : C, i < k →
      (pick (bitIndex i k) i k).testBit r = true := by
    intro i k hik
    fin_cases i <;> fin_cases k <;> first | (exfalso; revert hik; decide) | assumption
  have corr (i k : C) (hik : i < k) :
      (L2b_aux14 j i k).testBit r = true ↔ Edge Q (q i) (q k) := by
    rw [hq i k hik]
    have sel := chosen i k hik
    unfold pick at sel
    split at sel
    · rename_i h; exact iff_of_true sel h
    · rename_i h
      rw [Nat.testBit_xor, hu, Bool.true_xor] at sel
      simp [h, show (L2b_aux14 j i k).testBit r = false by simpa using sel]
  obtain ⟨s,hs,ht⟩ := changeLabels j g r (by simpa [Nat.testBit_two_pow_sub_one] using hu)
  refine ⟨s,hs,?_,?_⟩
  · intro x y hne
    obtain ⟨i,rfl⟩ := g.surjective x
    obtain ⟨k,rfl⟩ := g.surjective y
    have pg (u : C) : p (g u) = q u := p.apply_symm_apply _
    rw [pg,pg,ht]
    rcases lt_or_gt_of_ne (show i ≠ k by intro h; exact hne (congrArg g h)) with he|he
    · exact corr i k he
    rw [sy, corr k i he]
    exact ⟨L2a_aux3,L2a_aux3⟩
  intro x hx
  obtain ⟨v,rfl⟩ := g.surjective x
  rw [ht]
  cases h : may j a with
  | false => rw [hn h] at hx; exact (lt_irrefl _ hx).elim
  | true =>
    rw [if_pos h] at hd
    simpa only [L2b_aux14, if_pos rfl] using hd

theorem L2b_aux93 {P : PairTable} (hp : Doubly P) {U : Cube} (hq : Doubly (xz U))
    (p : Perm) (comp : Compatible P (xz U) (yz U))
    (req u z : ℕ) (hu : u.testBit z = true)
    (hr : ∀ x : C, req.testBit x.val = true → 0 < P (p x) (p x))
    (A : C → C → Bool) (B D : C → C → ℕ)
    (ea : ∀ x y, x ≠ y → (A x y = true ↔ Edge P (p x) (p y)))
    (eb : ∀ x y, x ≠ y → ((B x y).testBit z = true ↔ Edge (xz U) (p x) (p y)))
    (ed : ∀ x y, x ≠ y → ((D x y).testBit z = true ↔ Edge (yz U) (p x) (p y)))
    (xy' xz' yz' : C → C → ℕ)
    (uP : ∀ x y, 0 < P (p x) (p y) → (xy' x y).testBit z = true)
    (uB : ∀ x y, 0 < xz U (p x) (p y) → (xz' x y).testBit z = true)
    (uD : ∀ x y, 0 < yz U (p x) (p y) → (yz' x y).testBit z = true) :
    let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
    let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
    let no (v : ℕ) := u ^^^ v
    let ok := al fun x => al fun y =>
      (if x = y then (if req.testBit x.val then xy' x x else u)
       else if x < y then
         (if A x y then xy' x y ||| xy' y x else u) &&&
         (no (B x y) ||| xz' x y ||| xz' y x) &&&
         (no (D x y) ||| yz' x y ||| yz' y x)
       else u) &&&
      (if x = y then (ex (xy' x) &&& ex (fun v => xy' v x) &&& ex (fun v => xz' v x)) else u)
    let ban := ex fun x => ex fun y =>
      if x < y && A x y then ex fun r => ex fun s =>
        if r < s && x != r && x != s && y != r && y != s then
          B r s &&& (ex fun v => ex fun w =>
            if v < w && x != v && x != w && y != v && y != w &&
              r != v && r != w && s != v && s != w then D v w else 0)
        else 0
      else 0
    let valid := ok &&& no ban
    valid.testBit z = true := by
  intro ex al no ok ban valid
  have orDir {Q : PairTable} (M : C → C → ℕ)
      (hh : ∀ x y, 0 < Q (p x) (p y) → (M x y).testBit z = true)
      (x y : C) (hxy : Edge Q (p x) (p y)) : (M x y ||| M y x).testBit z = true := by
    rw [Nat.testBit_or, Bool.or_eq_true]
    exact (L2a_aux4 hxy).imp (hh x y) (hh y x)
  have neg (v : ℕ) : (no v).testBit z = true ↔ ¬ v.testBit z = true := by
    unfold no; rw [Nat.testBit_xor,hu,Bool.true_xor]; simp
  have all6 (f : C → ℕ) : (al f).testBit z = true ↔ ∀ i, (f i).testBit z = true :=
    L2a_aux9 f z
  have any6 (f : C → ℕ) : (ex f).testBit z = true ↔ ∃ i, (f i).testBit z = true :=
    L2a_aux8 f z
  have or_assoc_bit (x y w : ℕ) : (x ||| y ||| w).testBit z = true ↔
      x.testBit z = true ∨ (y ||| w).testBit z = true := by
    simp [Nat.testBit_or,or_assoc]
  let op (x y : C) :=
    (if x = y then (if req.testBit x.val then xy' x x else u)
     else if x < y then
       (if A x y then xy' x y ||| xy' y x else u) &&&
       (no (B x y) ||| xz' x y ||| xz' y x) &&&
       (no (D x y) ||| yz' x y ||| yz' y x)
     else u) &&&
    (if x = y then (ex (xy' x) &&& ex (fun v => xy' v x) &&& ex (fun v => xz' v x)) else u)
  have hok : ok.testBit z = true := by
    apply (all6 (fun x => al (op x))).mpr; intro x
    apply (all6 (op x)).mpr; intro y
    unfold op
    rw [Nat.testBit_and, Bool.and_eq_true]
    constructor
    · by_cases hxy : x = y
      · rw [if_pos hxy]
        split
        · exact uP x x (hr x ‹_›)
        exact hu
      rw [if_neg hxy]
      split
      · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · split
          · exact orDir xy' uP x y ((ea x y hxy).mp ‹_›)
          exact hu
        · rw [or_assoc_bit]
          by_cases e : (B x y).testBit z = true
          · exact Or.inr (orDir xz' uB x y ((eb x y hxy).mp e))
          exact Or.inl ((neg _).mpr e)
        · rw [or_assoc_bit]
          by_cases e : (D x y).testBit z = true
          · exact Or.inr (orDir yz' uD x y ((ed x y hxy).mp e))
          exact Or.inl ((neg _).mpr e)
      exact hu
    split
    · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true]
      refine ⟨⟨?_,?_⟩,?_⟩
      · exact L2b_aux10 _ (hp.1 (p x)) (by rw [hp.2.1]; norm_num) p z (xy' x) (uP x)
      · exact L2b_aux10 (fun i => P i (p x)) (fun i => hp.1 i (p x))
          (by rw [hp.2.2]; norm_num) p z (fun v => xy' v x) (fun v => uP v x)
      exact L2b_aux10 (fun i => xz U i (p x)) (fun i => hq.1 i (p x))
        (by rw [hq.2.2]; norm_num) p z (fun v => xz' v x) (fun v => uB v x)
    exact hu
  let last (x y r s v w : C) :=
    if v < w && x != v && x != w && y != v && y != w &&
      r != v && r != w && s != v && s != w then D v w else 0
  let mid (x y r s : C) :=
    if r < s && x != r && x != s && y != r && y != s then
      B r s &&& (ex fun v => ex (last x y r s v))
    else 0
  let fstPair (x y : C) :=
    if x < y && A x y then ex fun r => ex (mid x y r)
    else 0
  have hban : (no ban).testBit z = true := by
    apply (neg ban).mpr
    intro bad'
    obtain ⟨x,hx⟩ := (any6 (fun x => ex (fstPair x))).mp bad'
    obtain ⟨y,hy⟩ := (any6 (fstPair x)).mp hx
    unfold fstPair at hy
    split at hy
    case isFalse => simp at hy
    rename_i ea'
    obtain ⟨r',hr'⟩ := (any6 (fun r => ex (mid x y r))).mp hy
    obtain ⟨s',hs'⟩ := (any6 (mid x y r')).mp hr'
    unfold mid at hs'
    split at hs'
    case isFalse => simp at hs'
    rename_i eb'
    rw [Nat.testBit_and, Bool.and_eq_true] at hs'
    obtain ⟨hbb,hv⟩ := hs'
    obtain ⟨v,hv⟩ := (any6 (fun v => ex (last x y r' s' v))).mp hv
    obtain ⟨w,hw⟩ := (any6 (last x y r' s' v)).mp hv
    unfold last at hw
    split at hw
    case isFalse => simp at hw
    rename_i ed'
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ea' eb' ed'
    obtain ⟨h1,hax⟩ := ea'
    obtain ⟨⟨⟨⟨h2,hxr⟩,hxs⟩,hyr⟩,hys⟩ := eb'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h3,hxv⟩,hxw⟩,hyv⟩,hyw⟩,hrv⟩,hrw⟩,hsv⟩,hsw⟩ := ed'
    have inj := L2a_aux10 h1 h2 h3 hxr hxs hyr hys hxv hxw hyv hyw hrv hrw hsv hsw
    exact comp ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)).trans p,
      (ea x y h1.ne).mp hax, (eb r' s' h2.ne).mp hbb, (ed v w h3.ne).mp hw⟩
  unfold valid
  rw [Nat.testBit_and, hok, hban]; rfl

-- Only the first pool index is sliced. A strip has k rows and n columns.
-- Since n is one modulo k, each row and column meet in a bit of the strip.
theorem L2b_aux94 {n k i j : ℕ} (hk : 0 < k) (he : n % k = 1) (hi : i < k) (hj : j < n) :
    ∃ z, z < n * k ∧ z % k = i ∧ z % n = j := by
  let t := (i + k - j % k) % k
  have lt : t < k := Nat.mod_lt _ hk
  refine ⟨j + n * t, ?_, ?_, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]⟩
  · have h := Nat.mul_le_mul_left n (show t + 1 ≤ k by omega)
    rw [Nat.mul_succ] at h
    omega
  have heq : j % k + (i + k - j % k) = i + k := by
    have := Nat.mod_lt j hk
    omega
  rw [Nat.add_mod, Nat.mul_mod, he, one_mul, Nat.mod_eq_of_lt lt]
  unfold t
  rw [Nat.mod_mod, Nat.add_mod_mod, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

-- Strip widths, with n congruent to one modulo the width at every stage.
def L2b_aux95 : C → ℕ := ![116,196,178,284,248,248]
def L2b_aux96 : C → ℕ := ![21,11,11,6,6,6]

def L2b_aux97 (j : C) (a allow req : ℕ) (bad : (C → C → C → ℕ) → ℕ) (b : ℕ) : Bool :=
  let n := L2b_aux13 j
  let k := L2b_aux95 j
  let m := n * k
  let u := 2^m - 1
  let F (x y : C) := (L2b_aux14 j x y / 2^(k * b)) % 2^k
  let B (x y : C) := F x y * (u / (2^k - 1))
  let D (x y : C) := L2b_aux14 j x y * (u / (2^n - 1))
  let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
  let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
  let no (v : ℕ) := u ^^^ v
  let A (x y : C) := if x = y then allow.testBit x.val else
    a.testBit (bitIndex (min x y) (max x y))
  let T (x y z : C) := if A x y then B x z &&& D y z else 0
  let cut (M : C → C → ℕ) (x y : C) :=
    let row (r v : C) := ex fun w => if w = v then 0 else M r w
    let col (r v : C) := ex fun w => if w = r then 0 else M w v
    (al fun r => if r = x then u else row r y) &&&
    (al fun v => if v = y then u else col x v)
  let t (x y z : C) :=
    T x y z &&& cut (fun r v => ex (T r v)) x y &&&
      cut (fun r v => ex fun w => T r w v) x z &&&
      cut (fun r v => ex fun w => T w r v) y z
  let xy' (x y : C) := ex (t x y)
  let xz' (x z : C) := ex fun y => t x y z
  let yz' (y z : C) := ex fun x => t x y z
  let ok := al fun x => al fun y =>
    (if x = y then (if req.testBit x.val then xy' x x else u)
     else if x < y then
       (if A x y then xy' x y ||| xy' y x else u) &&&
       (no (B x y) ||| xz' x y ||| xz' y x) &&&
       (no (D x y) ||| yz' x y ||| yz' y x)
     else u) &&&
    (if x = y then (ex (xy' x) &&& ex (fun v => xy' v x) &&& ex (fun v => xz' v x)) else u)
  let ban := ex fun x => ex fun y =>
    if x < y && A x y then ex fun r => ex fun s =>
      if r < s && x != r && x != s && y != r && y != s then
        B r s &&& (ex fun v => ex fun w =>
          if v < w && x != v && x != w && y != v && y != w &&
            r != v && r != w && s != v && s != w then D v w else 0)
      else 0
    else 0
  let valid := ok &&& no ban
  decide ((∀ x y, B x y % 2^k = F x y ∧ B x y / 2^k = B x y % 2^(m-k) ∧
      D x y % 2^n = L2b_aux14 j x y ∧ D x y / 2^n = D x y % 2^(m-n)) ∧
    valid &&& bad t = 0)

set_option maxHeartbeats 400000 in
theorem L2b_aux98 (j : C) (a allow req : ℕ) (bad : (C → C → C → ℕ) → ℕ)
    (check : ∀ i : Fin (L2b_aux96 j), L2b_aux97 j a allow req bad i.val = true)
    {P : PairTable} {m' : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate j.val Q} P m') (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ a.testBit (bitIndex i k) = true))
    (ha : ∀ i : C, 0 < P (p i) (p i) → allow.testBit i.val = true)
    (hr : ∀ i : C, req.testBit i.val = true → 0 < P (p i) (p i))
    (l : Slot) (hl : 0 < m'.w l) :
    ∃ (t : C → C → C → ℕ) (b : ℕ), (bad t).testBit b = false ∧
      ∀ i k v, 0 < m'.t l (p i) (p k) (p v) → (t i k v).testBit b = true := by
  obtain ⟨⟨nn, -, hq, hd, comp⟩, eq⟩ := h.2.2.1 l hl
  let U := m'.t l
  change Candidate j.val (xz U) at hq
  change Candidate j.val (yz U) at hd
  change xy U = P at eq
  change Compatible (xy U) (xz U) (yz U) at comp
  rw [eq] at comp
  obtain ⟨r,hrn,er,dr⟩ := L2b_aux92 j p hq
  obtain ⟨s,hsn,es,ds⟩ := L2b_aux92 j p hd
  have sizes : ∀ i, 0 < L2b_aux95 i ∧ L2b_aux13 i % L2b_aux95 i = 1 ∧
      L2b_aux13 i ≤ L2b_aux96 i * L2b_aux95 i := by decide +kernel
  let b := r / L2b_aux95 j
  let n := L2b_aux13 j
  let k := L2b_aux95 j
  let m := n * k
  let u := 2^m - 1
  let F (x y : C) := (L2b_aux14 j x y / 2^(k * b)) % 2^k
  let B (x y : C) := F x y * (u / (2^k - 1))
  let D (x y : C) := L2b_aux14 j x y * (u / (2^n - 1))
  let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
  let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
  let no (v : ℕ) := u ^^^ v
  let A (x y : C) := if x = y then allow.testBit x.val else
    a.testBit (bitIndex (min x y) (max x y))
  let T (x y z : C) := if A x y then B x z &&& D y z else 0
  let cut (M : C → C → ℕ) (x y : C) :=
    let row (r v : C) := ex fun w => if w = v then 0 else M r w
    let col (r v : C) := ex fun w => if w = r then 0 else M w v
    (al fun r => if r = x then u else row r y) &&&
    (al fun v => if v = y then u else col x v)
  let t (x y z : C) :=
    T x y z &&& cut (fun r v => ex (T r v)) x y &&&
      cut (fun r v => ex fun w => T r w v) x z &&&
      cut (fun r v => ex fun w => T w r v) y z
  let xy' (x y : C) := ex (t x y)
  let xz' (x z : C) := ex fun y => t x y z
  let yz' (y z : C) := ex fun x => t x y z
  let ok := al fun x => al fun y =>
    (if x = y then (if req.testBit x.val then xy' x x else u)
     else if x < y then
       (if A x y then xy' x y ||| xy' y x else u) &&&
       (no (B x y) ||| xz' x y ||| xz' y x) &&&
       (no (D x y) ||| yz' x y ||| yz' y x)
     else u) &&&
    (if x = y then (ex (xy' x) &&& ex (fun v => xy' v x) &&& ex (fun v => xz' v x)) else u)
  let ban := ex fun x => ex fun y =>
    if x < y && A x y then ex fun r => ex fun s =>
      if r < s && x != r && x != s && y != r && y != s then
        B r s &&& (ex fun v => ex fun w =>
          if v < w && x != v && x != w && y != v && y != w &&
            r != v && r != w && s != v && s != w then D v w else 0)
      else 0
    else 0
  let valid := ok &&& no ban
  obtain ⟨hk,he,hsize⟩ := sizes j
  have hb : b < L2b_aux96 j := (Nat.div_lt_iff_lt_mul hk).mpr (lt_of_lt_of_le hrn hsize)
  have verify : ((∀ x y, B x y % 2^k = F x y ∧ B x y / 2^k = B x y % 2^(m-k) ∧
      D x y % 2^n = L2b_aux14 j x y ∧ D x y / 2^n = D x y % 2^(m-n)) ∧
    valid &&& bad t = 0) := by
    have htest := check ⟨b,hb⟩
    unfold L2b_aux97 at htest
    exact of_decide_eq_true htest
  have hrem : r % k < k := Nat.mod_lt _ hk
  obtain ⟨z,hz,zr,zs⟩ := L2b_aux94 hk he hrem hsn
  have hu : u.testBit z = true := by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hz
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hrn
  have hmk : k ≤ m := by
    exact le_trans (by rw [one_mul] : k ≤ 1 * k) (Nat.mul_le_mul_right _ hn)
  have hmn : n ≤ m := by
    exact le_trans (by rw [mul_one] : n ≤ n * 1) (Nat.mul_le_mul_left _ hk)
  have beq (x y : C) : (B x y).testBit z = (L2b_aux14 j x y).testBit r := by
    obtain ⟨h0,h1,-⟩ := verify.1 x y
    rw [L2a_aux7 (B := B x y) (m := m) (b := F x y) hk hmk h0 h1 z hz, zr]
    unfold F
    rw [Nat.testBit_mod_two_pow, decide_eq_true hrem, Bool.true_and, Nat.testBit_div_two_pow,
      show r % k + k * b = r from Nat.mod_add_div r k]
  have deq (x y : C) : (D x y).testBit z = (L2b_aux14 j x y).testBit s := by
    obtain ⟨-,-,h0,h1⟩ := verify.1 x y
    exact (L2a_aux7 (B := D x y) (m := m) (b := L2b_aux14 j x y) hn
      hmn h0 h1 z hz).trans (congrArg (L2b_aux14 j x y).testBit zs)
  have eb (x y : C) (hne : x ≠ y) : (B x y).testBit z = true ↔ Edge (xz U) (p x) (p y) :=
    by rw [beq]; exact er x y hne
  have ed (x y : C) (hne : x ≠ y) : (D x y).testBit z = true ↔ Edge (yz U) (p x) (p y) :=
    by rw [deq]; exact es x y hne
  have ea (x y : C) (hne : x ≠ y) : A x y = true ↔ Edge P (p x) (p y) := by
    unfold A; rw [if_neg hne]
    exact (L2b_aux7 hp p a hs hne).symm
  have hit (x y v : C) (h1 : 0 < U (p x) (p y) (p v)) :
      0 < P (p x) (p y) ∧ 0 < xz U (p x) (p v) ∧ 0 < yz U (p y) (p v) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← eq]
      exact h1.trans_le (L2a_aux1 _ (nn (p x) (p y)) (p v))
    · exact h1.trans_le (L2a_aux1 _ (fun w => nn (p x) w (p v)) (p y))
    exact h1.trans_le (L2a_aux1 _ (fun w => nn w (p y) (p v)) (p x))
  have base (x y v : C) (hh : 0 < U (p x) (p y) (p v)) :
      (T x y v).testBit z = true := by
    obtain ⟨h1,h2,h3⟩ := hit x y v hh
    have hxy : A x y = true := by
      by_cases e : x = y
      · subst y; exact (if_pos rfl : A x x = allow.testBit x.val).trans (ha x h1)
      exact (ea x y e).mpr ⟨p.injective.ne e,add_pos_of_pos_of_nonneg h1 (hp.1 _ _)⟩
    unfold T
    rw [if_pos hxy, Nat.testBit_and, Bool.and_eq_true, beq, deq]
    exact ⟨L2b_aux8 hq.1 er dr x v h2, L2b_aux8 hd.1 es ds y v h3⟩
  have pm (F : C → C → C → ℕ) (hf : ∀ x y v, 0 < U (p x) (p y) (p v) →
      (F x y v).testBit z = true) :
      (∀ x y, 0 < P (p x) (p y) → (ex (F x y)).testBit z = true) ∧
      (∀ x v, 0 < xz U (p x) (p v) → (ex fun y => F x y v).testBit z = true) ∧
      (∀ y v, 0 < yz U (p y) (p v) → (ex fun x => F x y v).testBit z = true) := by
    refine ⟨?_,?_,?_⟩
    · intro x y h0
      rw [← eq] at h0
      exact L2b_aux10 _ (nn (p x) (p y)) h0 p z _ (hf x y)
    · intro x v h0
      exact L2b_aux10 _ (fun w => nn (p x) w (p v)) h0 p z (fun y => F x y v) (fun y => hf x y v)
    intro y v h0
    exact L2b_aux10 _ (fun w => nn w (p y) (p v)) h0 p z (fun x => F x y v) (fun x => hf x y v)
  obtain ⟨hP,hB,hD⟩ := pm T base
  have mem (x y v : C) (hh : 0 < U (p x) (p y) (p v)) :
      (t x y v).testBit z = true := by
    obtain ⟨h1,h2,h3⟩ := hit x y v hh
    unfold t
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true,
      Nat.testBit_and, Bool.and_eq_true]
    exact ⟨⟨⟨base x y v hh, L2b_aux9 hp p z u hu _ hP x y h1⟩,
      L2b_aux9 hq.1 p z u hu _ hB x v h2⟩, L2b_aux9 hd.1 p z u hu _ hD y v h3⟩
  obtain ⟨uP,uB,uD⟩ := pm t mem
  have hv : valid.testBit z = true :=
    L2b_aux93 hp hq.1 p comp req u z hu hr A B D ea eb ed xy' xz' yz' uP uB uD
  refine ⟨t,z,?_,mem⟩
  have key : valid &&& bad t = 0 := verify.2
  have endeq := congrArg (fun a : ℕ => a.testBit z) key
  change (valid &&& bad t).testBit z = Nat.testBit 0 z at endeq
  rwa [Nat.testBit_and, hv, Bool.true_and, Nat.zero_testBit] at endeq

def L2b_aux99 := L2b_aux97 0 760 63 32 (fun t =>
        (t 2 2 3 ||| t 3 3 2))
def L2b_aux100 : PLift (L2b_aux99 0 = true) := ⟨by decide +kernel⟩
def L2b_aux101 : PLift (L2b_aux99 1 = true) := ⟨by decide +kernel⟩
def L2b_aux102 : PLift (L2b_aux99 2 = true) := ⟨by decide +kernel⟩
def L2b_aux103 : PLift (L2b_aux99 3 = true) := ⟨by decide +kernel⟩
def L2b_aux104 : PLift (L2b_aux99 4 = true) := ⟨by decide +kernel⟩
def L2b_aux105 : PLift (L2b_aux99 5 = true) := ⟨by decide +kernel⟩
def L2b_aux106 : PLift (L2b_aux99 6 = true) := ⟨by decide +kernel⟩
def L2b_aux107 : PLift (L2b_aux99 7 = true) := ⟨by decide +kernel⟩
def L2b_aux108 : PLift (L2b_aux99 8 = true) := ⟨by decide +kernel⟩
def L2b_aux109 : PLift (L2b_aux99 9 = true) := ⟨by decide +kernel⟩
def L2b_aux110 : PLift (L2b_aux99 10 = true) := ⟨by decide +kernel⟩
def L2b_aux111 : PLift (L2b_aux99 11 = true) := ⟨by decide +kernel⟩
def L2b_aux112 : PLift (L2b_aux99 12 = true) := ⟨by decide +kernel⟩
def L2b_aux113 : PLift (L2b_aux99 13 = true) := ⟨by decide +kernel⟩
def L2b_aux114 : PLift (L2b_aux99 14 = true) := ⟨by decide +kernel⟩
def L2b_aux115 : PLift (L2b_aux99 15 = true) := ⟨by decide +kernel⟩
def L2b_aux116 : PLift (L2b_aux99 16 = true) := ⟨by decide +kernel⟩
def L2b_aux117 : PLift (L2b_aux99 17 = true) := ⟨by decide +kernel⟩
def L2b_aux118 : PLift (L2b_aux99 18 = true) := ⟨by decide +kernel⟩
def L2b_aux119 : PLift (L2b_aux99 19 = true) := ⟨by decide +kernel⟩
def L2b_aux120 : PLift (L2b_aux99 20 = true) := ⟨by decide +kernel⟩
theorem L2b_aux121 : ∀ i : Fin 21, L2b_aux99 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux100.down
  · exact L2b_aux101.down
  · exact L2b_aux102.down
  · exact L2b_aux103.down
  · exact L2b_aux104.down
  · exact L2b_aux105.down
  · exact L2b_aux106.down
  · exact L2b_aux107.down
  · exact L2b_aux108.down
  · exact L2b_aux109.down
  · exact L2b_aux110.down
  · exact L2b_aux111.down
  · exact L2b_aux112.down
  · exact L2b_aux113.down
  · exact L2b_aux114.down
  · exact L2b_aux115.down
  · exact L2b_aux116.down
  · exact L2b_aux117.down
  · exact L2b_aux118.down
  · exact L2b_aux119.down
  · exact L2b_aux120.down

theorem L2b_aux122 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 0 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (760 : ℕ).testBit (bitIndex i k) = true))
    (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 2) (p 2) ∧ ¬ 0 < P (p 3) (p 3) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (63 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (32 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 0 760 63 32 (fun t =>
        (t 2 2 3 ||| t 3 3 2)) L2b_aux121 hp h p hs ha hr
  constructor
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 3)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 2 2 3 he] at hb
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 2)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 3 3 2 he] at hb

def L2b_aux123 := L2b_aux97 0 760 51 32 (fun t =>
        (t 5 5 0))
def L2b_aux124 : PLift (L2b_aux123 0 = true) := ⟨by decide +kernel⟩
def L2b_aux125 : PLift (L2b_aux123 1 = true) := ⟨by decide +kernel⟩
def L2b_aux126 : PLift (L2b_aux123 2 = true) := ⟨by decide +kernel⟩
def L2b_aux127 : PLift (L2b_aux123 3 = true) := ⟨by decide +kernel⟩
def L2b_aux128 : PLift (L2b_aux123 4 = true) := ⟨by decide +kernel⟩
def L2b_aux129 : PLift (L2b_aux123 5 = true) := ⟨by decide +kernel⟩
def L2b_aux130 : PLift (L2b_aux123 6 = true) := ⟨by decide +kernel⟩
def L2b_aux131 : PLift (L2b_aux123 7 = true) := ⟨by decide +kernel⟩
def L2b_aux132 : PLift (L2b_aux123 8 = true) := ⟨by decide +kernel⟩
def L2b_aux133 : PLift (L2b_aux123 9 = true) := ⟨by decide +kernel⟩
def L2b_aux134 : PLift (L2b_aux123 10 = true) := ⟨by decide +kernel⟩
def L2b_aux135 : PLift (L2b_aux123 11 = true) := ⟨by decide +kernel⟩
def L2b_aux136 : PLift (L2b_aux123 12 = true) := ⟨by decide +kernel⟩
def L2b_aux137 : PLift (L2b_aux123 13 = true) := ⟨by decide +kernel⟩
def L2b_aux138 : PLift (L2b_aux123 14 = true) := ⟨by decide +kernel⟩
def L2b_aux139 : PLift (L2b_aux123 15 = true) := ⟨by decide +kernel⟩
def L2b_aux140 : PLift (L2b_aux123 16 = true) := ⟨by decide +kernel⟩
def L2b_aux141 : PLift (L2b_aux123 17 = true) := ⟨by decide +kernel⟩
def L2b_aux142 : PLift (L2b_aux123 18 = true) := ⟨by decide +kernel⟩
def L2b_aux143 : PLift (L2b_aux123 19 = true) := ⟨by decide +kernel⟩
def L2b_aux144 : PLift (L2b_aux123 20 = true) := ⟨by decide +kernel⟩
theorem L2b_aux145 : ∀ i : Fin 21, L2b_aux123 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux124.down
  · exact L2b_aux125.down
  · exact L2b_aux126.down
  · exact L2b_aux127.down
  · exact L2b_aux128.down
  · exact L2b_aux129.down
  · exact L2b_aux130.down
  · exact L2b_aux131.down
  · exact L2b_aux132.down
  · exact L2b_aux133.down
  · exact L2b_aux134.down
  · exact L2b_aux135.down
  · exact L2b_aux136.down
  · exact L2b_aux137.down
  · exact L2b_aux138.down
  · exact L2b_aux139.down
  · exact L2b_aux140.down
  · exact L2b_aux141.down
  · exact L2b_aux142.down
  · exact L2b_aux143.down
  · exact L2b_aux144.down

theorem L2b_aux146 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 0 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (760 : ℕ).testBit (bitIndex i k) = true))
    (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 5) (p 5) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (51 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (32 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 0 760 51 32 (fun t =>
        (t 5 5 0)) L2b_aux145 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 0)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 5 5 0 he] at hb

def L2b_aux147 := L2b_aux97 1 662 63 32 (fun t =>
        (t 1 1 4 ||| t 4 4 1))
def L2b_aux148 : PLift (L2b_aux147 0 = true) := ⟨by decide +kernel⟩
def L2b_aux149 : PLift (L2b_aux147 1 = true) := ⟨by decide +kernel⟩
def L2b_aux150 : PLift (L2b_aux147 2 = true) := ⟨by decide +kernel⟩
def L2b_aux151 : PLift (L2b_aux147 3 = true) := ⟨by decide +kernel⟩
def L2b_aux152 : PLift (L2b_aux147 4 = true) := ⟨by decide +kernel⟩
def L2b_aux153 : PLift (L2b_aux147 5 = true) := ⟨by decide +kernel⟩
def L2b_aux154 : PLift (L2b_aux147 6 = true) := ⟨by decide +kernel⟩
def L2b_aux155 : PLift (L2b_aux147 7 = true) := ⟨by decide +kernel⟩
def L2b_aux156 : PLift (L2b_aux147 8 = true) := ⟨by decide +kernel⟩
def L2b_aux157 : PLift (L2b_aux147 9 = true) := ⟨by decide +kernel⟩
def L2b_aux158 : PLift (L2b_aux147 10 = true) := ⟨by decide +kernel⟩
theorem L2b_aux159 : ∀ i : Fin 11, L2b_aux147 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux148.down
  · exact L2b_aux149.down
  · exact L2b_aux150.down
  · exact L2b_aux151.down
  · exact L2b_aux152.down
  · exact L2b_aux153.down
  · exact L2b_aux154.down
  · exact L2b_aux155.down
  · exact L2b_aux156.down
  · exact L2b_aux157.down
  · exact L2b_aux158.down

theorem L2b_aux160 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 1 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (662 : ℕ).testBit (bitIndex i k) = true))
    (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 1) (p 1) ∧ ¬ 0 < P (p 4) (p 4) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (63 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (32 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 1 662 63 32 (fun t =>
        (t 1 1 4 ||| t 4 4 1)) L2b_aux159 hp h p hs ha hr
  constructor
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 4)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 1 1 4 he] at hb
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 1)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 4 4 1 he] at hb

def L2b_aux161 := L2b_aux97 1 662 45 32 (fun t =>
        (t 2 2 3 ||| t 3 3 2))
def L2b_aux162 : PLift (L2b_aux161 0 = true) := ⟨by decide +kernel⟩
def L2b_aux163 : PLift (L2b_aux161 1 = true) := ⟨by decide +kernel⟩
def L2b_aux164 : PLift (L2b_aux161 2 = true) := ⟨by decide +kernel⟩
def L2b_aux165 : PLift (L2b_aux161 3 = true) := ⟨by decide +kernel⟩
def L2b_aux166 : PLift (L2b_aux161 4 = true) := ⟨by decide +kernel⟩
def L2b_aux167 : PLift (L2b_aux161 5 = true) := ⟨by decide +kernel⟩
def L2b_aux168 : PLift (L2b_aux161 6 = true) := ⟨by decide +kernel⟩
def L2b_aux169 : PLift (L2b_aux161 7 = true) := ⟨by decide +kernel⟩
def L2b_aux170 : PLift (L2b_aux161 8 = true) := ⟨by decide +kernel⟩
def L2b_aux171 : PLift (L2b_aux161 9 = true) := ⟨by decide +kernel⟩
def L2b_aux172 : PLift (L2b_aux161 10 = true) := ⟨by decide +kernel⟩
theorem L2b_aux173 : ∀ i : Fin 11, L2b_aux161 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux162.down
  · exact L2b_aux163.down
  · exact L2b_aux164.down
  · exact L2b_aux165.down
  · exact L2b_aux166.down
  · exact L2b_aux167.down
  · exact L2b_aux168.down
  · exact L2b_aux169.down
  · exact L2b_aux170.down
  · exact L2b_aux171.down
  · exact L2b_aux172.down

theorem L2b_aux174 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 1 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (662 : ℕ).testBit (bitIndex i k) = true))
    (h1 : ¬ 0 < P (p 1) (p 1)) (h4 : ¬ 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 2) (p 2) ∧ ¬ 0 < P (p 3) (p 3) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (45 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro e; exact (h1 e).elim
    · intro; decide
    · intro; decide
    · intro e; exact (h4 e).elim
    · intro; decide
  have hr : ∀ i : C, (32 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 1 662 45 32 (fun t =>
        (t 2 2 3 ||| t 3 3 2)) L2b_aux173 hp h p hs ha hr
  constructor
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 3)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 2 2 3 he] at hb
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 2)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 3 3 2 he] at hb

def L2b_aux175 := L2b_aux97 1 662 33 32 (fun t =>
        (((t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4) &&& (t 5 5 1 ||| t 5 5 4)) ||| ((t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4) &&& t 5 0 2) ||| ((t 5 5 1 ||| t 5 5 4) &&& t 5 0 2)))
def L2b_aux176 : PLift (L2b_aux175 0 = true) := ⟨by decide +kernel⟩
def L2b_aux177 : PLift (L2b_aux175 1 = true) := ⟨by decide +kernel⟩
def L2b_aux178 : PLift (L2b_aux175 2 = true) := ⟨by decide +kernel⟩
def L2b_aux179 : PLift (L2b_aux175 3 = true) := ⟨by decide +kernel⟩
def L2b_aux180 : PLift (L2b_aux175 4 = true) := ⟨by decide +kernel⟩
def L2b_aux181 : PLift (L2b_aux175 5 = true) := ⟨by decide +kernel⟩
def L2b_aux182 : PLift (L2b_aux175 6 = true) := ⟨by decide +kernel⟩
def L2b_aux183 : PLift (L2b_aux175 7 = true) := ⟨by decide +kernel⟩
def L2b_aux184 : PLift (L2b_aux175 8 = true) := ⟨by decide +kernel⟩
def L2b_aux185 : PLift (L2b_aux175 9 = true) := ⟨by decide +kernel⟩
def L2b_aux186 : PLift (L2b_aux175 10 = true) := ⟨by decide +kernel⟩
theorem L2b_aux187 : ∀ i : Fin 11, L2b_aux175 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux176.down
  · exact L2b_aux177.down
  · exact L2b_aux178.down
  · exact L2b_aux179.down
  · exact L2b_aux180.down
  · exact L2b_aux181.down
  · exact L2b_aux182.down
  · exact L2b_aux183.down
  · exact L2b_aux184.down
  · exact L2b_aux185.down
  · exact L2b_aux186.down

theorem L2b_aux188 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 1 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (662 : ℕ).testBit (bitIndex i k) = true))
    (h1 : ¬ 0 < P (p 1) (p 1)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h4 : ¬ 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ∀ l, 0 < m.w l → ∃ (t : C → C → C → ℕ) (b : ℕ),
      ((((t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4) &&& (t 5 5 1 ||| t 5 5 4)) ||| ((t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4) &&& t 5 0 2) ||| ((t 5 5 1 ||| t 5 5 4) &&& t 5 0 2))).testBit b = false ∧
      ∀ i k v, 0 < m.t l (p i) (p k) (p v) → (t i k v).testBit b = true := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (33 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro e; exact (h1 e).elim
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro e; exact (h4 e).elim
    · intro; decide
  have hr : ∀ i : C, (32 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 1 662 33 32 (fun t =>
        (((t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4) &&& (t 5 5 1 ||| t 5 5 4)) ||| ((t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4) &&& t 5 0 2) ||| ((t 5 5 1 ||| t 5 5 4) &&& t 5 0 2))) L2b_aux187 hp h p hs ha hr
  exact run

def L2b_aux189 := L2b_aux97 2 692 63 48 (fun t =>
        (t 4 4 1))
def L2b_aux190 : PLift (L2b_aux189 0 = true) := ⟨by decide +kernel⟩
def L2b_aux191 : PLift (L2b_aux189 1 = true) := ⟨by decide +kernel⟩
def L2b_aux192 : PLift (L2b_aux189 2 = true) := ⟨by decide +kernel⟩
def L2b_aux193 : PLift (L2b_aux189 3 = true) := ⟨by decide +kernel⟩
def L2b_aux194 : PLift (L2b_aux189 4 = true) := ⟨by decide +kernel⟩
def L2b_aux195 : PLift (L2b_aux189 5 = true) := ⟨by decide +kernel⟩
def L2b_aux196 : PLift (L2b_aux189 6 = true) := ⟨by decide +kernel⟩
def L2b_aux197 : PLift (L2b_aux189 7 = true) := ⟨by decide +kernel⟩
def L2b_aux198 : PLift (L2b_aux189 8 = true) := ⟨by decide +kernel⟩
def L2b_aux199 : PLift (L2b_aux189 9 = true) := ⟨by decide +kernel⟩
def L2b_aux200 : PLift (L2b_aux189 10 = true) := ⟨by decide +kernel⟩
theorem L2b_aux201 : ∀ i : Fin 11, L2b_aux189 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux190.down
  · exact L2b_aux191.down
  · exact L2b_aux192.down
  · exact L2b_aux193.down
  · exact L2b_aux194.down
  · exact L2b_aux195.down
  · exact L2b_aux196.down
  · exact L2b_aux197.down
  · exact L2b_aux198.down
  · exact L2b_aux199.down
  · exact L2b_aux200.down

theorem L2b_aux202 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 2 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (692 : ℕ).testBit (bitIndex i k) = true))
    (h4 : 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 4) (p 4) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (63 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (48 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 2 692 63 48 (fun t =>
        (t 4 4 1)) L2b_aux201 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 1)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 4 4 1 he] at hb

def L2b_aux203 := L2b_aux97 3 657 63 48 (fun t =>
        (t 2 2 3 ||| t 3 3 2))
def L2b_aux204 : PLift (L2b_aux203 0 = true) := ⟨by decide +kernel⟩
def L2b_aux205 : PLift (L2b_aux203 1 = true) := ⟨by decide +kernel⟩
def L2b_aux206 : PLift (L2b_aux203 2 = true) := ⟨by decide +kernel⟩
def L2b_aux207 : PLift (L2b_aux203 3 = true) := ⟨by decide +kernel⟩
def L2b_aux208 : PLift (L2b_aux203 4 = true) := ⟨by decide +kernel⟩
def L2b_aux209 : PLift (L2b_aux203 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux210 : ∀ i : Fin 6, L2b_aux203 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux204.down
  · exact L2b_aux205.down
  · exact L2b_aux206.down
  · exact L2b_aux207.down
  · exact L2b_aux208.down
  · exact L2b_aux209.down

theorem L2b_aux211 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 3 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (657 : ℕ).testBit (bitIndex i k) = true))
    (h4 : 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 2) (p 2) ∧ ¬ 0 < P (p 3) (p 3) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (63 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (48 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 3 657 63 48 (fun t =>
        (t 2 2 3 ||| t 3 3 2)) L2b_aux210 hp h p hs ha hr
  constructor
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 3)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 2 2 3 he] at hb
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 2)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 3 3 2 he] at hb

def L2b_aux212 := L2b_aux97 3 657 51 49 (fun t =>
        (t 4 4 1))
def L2b_aux213 : PLift (L2b_aux212 0 = true) := ⟨by decide +kernel⟩
def L2b_aux214 : PLift (L2b_aux212 1 = true) := ⟨by decide +kernel⟩
def L2b_aux215 : PLift (L2b_aux212 2 = true) := ⟨by decide +kernel⟩
def L2b_aux216 : PLift (L2b_aux212 3 = true) := ⟨by decide +kernel⟩
def L2b_aux217 : PLift (L2b_aux212 4 = true) := ⟨by decide +kernel⟩
def L2b_aux218 : PLift (L2b_aux212 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux219 : ∀ i : Fin 6, L2b_aux212 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux213.down
  · exact L2b_aux214.down
  · exact L2b_aux215.down
  · exact L2b_aux216.down
  · exact L2b_aux217.down
  · exact L2b_aux218.down

theorem L2b_aux220 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 3 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (657 : ℕ).testBit (bitIndex i k) = true))
    (h0 : 0 < P (p 0) (p 0)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h4 : 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 4) (p 4) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (51 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (49 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 3 657 51 49 (fun t =>
        (t 4 4 1)) L2b_aux219 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 1)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 4 4 1 he] at hb

def L2b_aux221 := L2b_aux97 3 657 51 50 (fun t =>
        (t 5 5 0))
def L2b_aux222 : PLift (L2b_aux221 0 = true) := ⟨by decide +kernel⟩
def L2b_aux223 : PLift (L2b_aux221 1 = true) := ⟨by decide +kernel⟩
def L2b_aux224 : PLift (L2b_aux221 2 = true) := ⟨by decide +kernel⟩
def L2b_aux225 : PLift (L2b_aux221 3 = true) := ⟨by decide +kernel⟩
def L2b_aux226 : PLift (L2b_aux221 4 = true) := ⟨by decide +kernel⟩
def L2b_aux227 : PLift (L2b_aux221 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux228 : ∀ i : Fin 6, L2b_aux221 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux222.down
  · exact L2b_aux223.down
  · exact L2b_aux224.down
  · exact L2b_aux225.down
  · exact L2b_aux226.down
  · exact L2b_aux227.down

theorem L2b_aux229 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 3 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (657 : ℕ).testBit (bitIndex i k) = true))
    (h1 : 0 < P (p 1) (p 1)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h4 : 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 5) (p 5) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (51 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (50 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 3 657 51 50 (fun t =>
        (t 5 5 0)) L2b_aux228 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 0)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 5 5 0 he] at hb

def L2b_aux230 := L2b_aux97 3 657 48 48 (fun t =>
        (t 4 4 2))
def L2b_aux231 : PLift (L2b_aux230 0 = true) := ⟨by decide +kernel⟩
def L2b_aux232 : PLift (L2b_aux230 1 = true) := ⟨by decide +kernel⟩
def L2b_aux233 : PLift (L2b_aux230 2 = true) := ⟨by decide +kernel⟩
def L2b_aux234 : PLift (L2b_aux230 3 = true) := ⟨by decide +kernel⟩
def L2b_aux235 : PLift (L2b_aux230 4 = true) := ⟨by decide +kernel⟩
def L2b_aux236 : PLift (L2b_aux230 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux237 : ∀ i : Fin 6, L2b_aux230 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux231.down
  · exact L2b_aux232.down
  · exact L2b_aux233.down
  · exact L2b_aux234.down
  · exact L2b_aux235.down
  · exact L2b_aux236.down

theorem L2b_aux238 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 3 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (657 : ℕ).testBit (bitIndex i k) = true))
    (h0 : ¬ 0 < P (p 0) (p 0)) (h1 : ¬ 0 < P (p 1) (p 1)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h4 : 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 4) (p 4) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (48 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro e; exact (h0 e).elim
    · intro e; exact (h1 e).elim
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (48 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 3 657 48 48 (fun t =>
        (t 4 4 2)) L2b_aux237 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 2)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 4 4 2 he] at hb

def L2b_aux239 := L2b_aux97 4 920 63 0 (fun t =>
        (t 2 2 3 ||| t 3 3 2))
def L2b_aux240 : PLift (L2b_aux239 0 = true) := ⟨by decide +kernel⟩
def L2b_aux241 : PLift (L2b_aux239 1 = true) := ⟨by decide +kernel⟩
def L2b_aux242 : PLift (L2b_aux239 2 = true) := ⟨by decide +kernel⟩
def L2b_aux243 : PLift (L2b_aux239 3 = true) := ⟨by decide +kernel⟩
def L2b_aux244 : PLift (L2b_aux239 4 = true) := ⟨by decide +kernel⟩
def L2b_aux245 : PLift (L2b_aux239 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux246 : ∀ i : Fin 6, L2b_aux239 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux240.down
  · exact L2b_aux241.down
  · exact L2b_aux242.down
  · exact L2b_aux243.down
  · exact L2b_aux244.down
  · exact L2b_aux245.down

theorem L2b_aux247 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 4 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (920 : ℕ).testBit (bitIndex i k) = true))
     :
    ¬ 0 < P (p 2) (p 2) ∧ ¬ 0 < P (p 3) (p 3) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (63 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (0 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> intro e <;> exfalso <;> revert e <;> decide
  have run := L2b_aux98 4 920 63 0 (fun t =>
        (t 2 2 3 ||| t 3 3 2)) L2b_aux246 hp h p hs ha hr
  constructor
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 3)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 2 2 3 he] at hb
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 2)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 3 3 2 he] at hb

def L2b_aux248 := L2b_aux97 4 920 51 17 (fun t =>
        (t 1 1 5 ||| t 5 5 1))
def L2b_aux249 : PLift (L2b_aux248 0 = true) := ⟨by decide +kernel⟩
def L2b_aux250 : PLift (L2b_aux248 1 = true) := ⟨by decide +kernel⟩
def L2b_aux251 : PLift (L2b_aux248 2 = true) := ⟨by decide +kernel⟩
def L2b_aux252 : PLift (L2b_aux248 3 = true) := ⟨by decide +kernel⟩
def L2b_aux253 : PLift (L2b_aux248 4 = true) := ⟨by decide +kernel⟩
def L2b_aux254 : PLift (L2b_aux248 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux255 : ∀ i : Fin 6, L2b_aux248 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux249.down
  · exact L2b_aux250.down
  · exact L2b_aux251.down
  · exact L2b_aux252.down
  · exact L2b_aux253.down
  · exact L2b_aux254.down

theorem L2b_aux256 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 4 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (920 : ℕ).testBit (bitIndex i k) = true))
    (h0 : 0 < P (p 0) (p 0)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h4 : 0 < P (p 4) (p 4)) :
    ¬ 0 < P (p 1) (p 1) ∧ ¬ 0 < P (p 5) (p 5) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (51 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (17 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 4 920 51 17 (fun t =>
        (t 1 1 5 ||| t 5 5 1)) L2b_aux255 hp h p hs ha hr
  constructor
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 5)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 1 1 5 he] at hb
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 1)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 5 5 1 he] at hb

def L2b_aux257 := L2b_aux97 4 920 17 17 (fun t =>
        (t 0 0 1))
def L2b_aux258 : PLift (L2b_aux257 0 = true) := ⟨by decide +kernel⟩
def L2b_aux259 : PLift (L2b_aux257 1 = true) := ⟨by decide +kernel⟩
def L2b_aux260 : PLift (L2b_aux257 2 = true) := ⟨by decide +kernel⟩
def L2b_aux261 : PLift (L2b_aux257 3 = true) := ⟨by decide +kernel⟩
def L2b_aux262 : PLift (L2b_aux257 4 = true) := ⟨by decide +kernel⟩
def L2b_aux263 : PLift (L2b_aux257 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux264 : ∀ i : Fin 6, L2b_aux257 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux258.down
  · exact L2b_aux259.down
  · exact L2b_aux260.down
  · exact L2b_aux261.down
  · exact L2b_aux262.down
  · exact L2b_aux263.down

theorem L2b_aux265 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 4 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (920 : ℕ).testBit (bitIndex i k) = true))
    (h0 : 0 < P (p 0) (p 0)) (h1 : ¬ 0 < P (p 1) (p 1)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h4 : 0 < P (p 4) (p 4)) (h5 : ¬ 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 0) (p 0) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (17 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro e; exact (h1 e).elim
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro; decide
    · intro e; exact (h5 e).elim
  have hr : ∀ i : C, (17 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 4 920 17 17 (fun t =>
        (t 0 0 1)) L2b_aux264 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 1)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 0 0 1 he] at hb

def L2b_aux266 := L2b_aux97 4 920 3 1 (fun t =>
        (t 0 0 1))
def L2b_aux267 : PLift (L2b_aux266 0 = true) := ⟨by decide +kernel⟩
def L2b_aux268 : PLift (L2b_aux266 1 = true) := ⟨by decide +kernel⟩
def L2b_aux269 : PLift (L2b_aux266 2 = true) := ⟨by decide +kernel⟩
def L2b_aux270 : PLift (L2b_aux266 3 = true) := ⟨by decide +kernel⟩
def L2b_aux271 : PLift (L2b_aux266 4 = true) := ⟨by decide +kernel⟩
def L2b_aux272 : PLift (L2b_aux266 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux273 : ∀ i : Fin 6, L2b_aux266 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux267.down
  · exact L2b_aux268.down
  · exact L2b_aux269.down
  · exact L2b_aux270.down
  · exact L2b_aux271.down
  · exact L2b_aux272.down

theorem L2b_aux274 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 4 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (920 : ℕ).testBit (bitIndex i k) = true))
    (h0 : 0 < P (p 0) (p 0)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h4 : ¬ 0 < P (p 4) (p 4)) (h5 : ¬ 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 0) (p 0) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (3 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro he; exact (h2 he).elim
    · intro he; exact (h3 he).elim
    · intro he; exact (h4 he).elim
    · intro he; exact (h5 he).elim
  have hr : ∀ i : C, (1 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 4 920 3 1 (fun t =>
        (t 0 0 1)) L2b_aux273 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 1)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 0 0 1 he] at hb

def L2b_aux275 := L2b_aux97 5 656 51 33 (fun t =>
        (t 0 0 2))
def L2b_aux276 : PLift (L2b_aux275 0 = true) := ⟨by decide +kernel⟩
def L2b_aux277 : PLift (L2b_aux275 1 = true) := ⟨by decide +kernel⟩
def L2b_aux278 : PLift (L2b_aux275 2 = true) := ⟨by decide +kernel⟩
def L2b_aux279 : PLift (L2b_aux275 3 = true) := ⟨by decide +kernel⟩
def L2b_aux280 : PLift (L2b_aux275 4 = true) := ⟨by decide +kernel⟩
def L2b_aux281 : PLift (L2b_aux275 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux282 : ∀ i : Fin 6, L2b_aux275 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux276.down
  · exact L2b_aux277.down
  · exact L2b_aux278.down
  · exact L2b_aux279.down
  · exact L2b_aux280.down
  · exact L2b_aux281.down

theorem L2b_aux283 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 5 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (656 : ℕ).testBit (bitIndex i k) = true))
    (h0 : 0 < P (p 0) (p 0)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 0) (p 0) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (51 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (33 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 5 656 51 33 (fun t =>
        (t 0 0 2)) L2b_aux282 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 2)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 0 0 2 he] at hb

def L2b_aux284 := L2b_aux97 5 656 45 33 (fun t =>
        (t 0 0 1))
def L2b_aux285 : PLift (L2b_aux284 0 = true) := ⟨by decide +kernel⟩
def L2b_aux286 : PLift (L2b_aux284 1 = true) := ⟨by decide +kernel⟩
def L2b_aux287 : PLift (L2b_aux284 2 = true) := ⟨by decide +kernel⟩
def L2b_aux288 : PLift (L2b_aux284 3 = true) := ⟨by decide +kernel⟩
def L2b_aux289 : PLift (L2b_aux284 4 = true) := ⟨by decide +kernel⟩
def L2b_aux290 : PLift (L2b_aux284 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux291 : ∀ i : Fin 6, L2b_aux284 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux285.down
  · exact L2b_aux286.down
  · exact L2b_aux287.down
  · exact L2b_aux288.down
  · exact L2b_aux289.down
  · exact L2b_aux290.down

theorem L2b_aux292 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 5 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (656 : ℕ).testBit (bitIndex i k) = true))
    (h0 : 0 < P (p 0) (p 0)) (h1 : ¬ 0 < P (p 1) (p 1)) (h4 : ¬ 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 0) (p 0) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (45 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro e; exact (h1 e).elim
    · intro; decide
    · intro; decide
    · intro e; exact (h4 e).elim
    · intro; decide
  have hr : ∀ i : C, (33 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 5 656 45 33 (fun t =>
        (t 0 0 1)) L2b_aux291 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 1)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 0 0 1 he] at hb

def L2b_aux293 := L2b_aux97 5 656 63 63 (fun t =>
        let l0 := (t 0 0 1 ||| t 0 0 2 ||| t 0 0 3 ||| t 0 0 4);
        let l1 := (t 1 1 0 ||| t 1 1 2 ||| t 1 1 3 ||| t 1 1 5);
        let l2 := (t 2 2 0 ||| t 2 2 1 ||| t 2 2 4 ||| t 2 2 5);
        let l3 := (t 3 3 0 ||| t 3 3 1 ||| t 3 3 4 ||| t 3 3 5);
        let l4 := (t 4 4 0 ||| t 4 4 2 ||| t 4 4 3 ||| t 4 4 5);
        let l5 := (t 5 5 1 ||| t 5 5 2 ||| t 5 5 3 ||| t 5 5 4);
        let eo := (t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4);
        (t 0 0 5 &&& (eo ||| l0 ||| l1 ||| l2 ||| l3 ||| l4 ||| l5)) |||
        (eo &&& ((l0 &&& l1 &&& l2 &&& l3) |||
          (l0 &&& l1 &&& l2 &&& l4) |||
          (l0 &&& l1 &&& l2 &&& l5) |||
          (l0 &&& l1 &&& l3 &&& l4) |||
          (l0 &&& l1 &&& l3 &&& l5) |||
          (l0 &&& l1 &&& l4 &&& l5) |||
          (l0 &&& l2 &&& l3 &&& l4) |||
          (l0 &&& l2 &&& l3 &&& l5) |||
          (l0 &&& l2 &&& l4 &&& l5) |||
          (l0 &&& l3 &&& l4 &&& l5) |||
          (l1 &&& l2 &&& l3 &&& l4) |||
          (l1 &&& l2 &&& l3 &&& l5) |||
          (l1 &&& l2 &&& l4 &&& l5) |||
          (l1 &&& l3 &&& l4 &&& l5) |||
          (l2 &&& l3 &&& l4 &&& l5))))
def L2b_aux294 : PLift (L2b_aux293 0 = true) := ⟨by decide +kernel⟩
def L2b_aux295 : PLift (L2b_aux293 1 = true) := ⟨by decide +kernel⟩
def L2b_aux296 : PLift (L2b_aux293 2 = true) := ⟨by decide +kernel⟩
def L2b_aux297 : PLift (L2b_aux293 3 = true) := ⟨by decide +kernel⟩
def L2b_aux298 : PLift (L2b_aux293 4 = true) := ⟨by decide +kernel⟩
def L2b_aux299 : PLift (L2b_aux293 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux300 : ∀ i : Fin 6, L2b_aux293 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux294.down
  · exact L2b_aux295.down
  · exact L2b_aux296.down
  · exact L2b_aux297.down
  · exact L2b_aux298.down
  · exact L2b_aux299.down

theorem L2b_aux301 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 5 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (656 : ℕ).testBit (bitIndex i k) = true))
    (h0 : 0 < P (p 0) (p 0)) (h1 : 0 < P (p 1) (p 1)) (h2 : 0 < P (p 2) (p 2)) (h3 : 0 < P (p 3) (p 3)) (h4 : 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ∀ l, 0 < m.w l → ∃ (t : C → C → C → ℕ) (b : ℕ),
      (let l0 := (t 0 0 1 ||| t 0 0 2 ||| t 0 0 3 ||| t 0 0 4);
        let l1 := (t 1 1 0 ||| t 1 1 2 ||| t 1 1 3 ||| t 1 1 5);
        let l2 := (t 2 2 0 ||| t 2 2 1 ||| t 2 2 4 ||| t 2 2 5);
        let l3 := (t 3 3 0 ||| t 3 3 1 ||| t 3 3 4 ||| t 3 3 5);
        let l4 := (t 4 4 0 ||| t 4 4 2 ||| t 4 4 3 ||| t 4 4 5);
        let l5 := (t 5 5 1 ||| t 5 5 2 ||| t 5 5 3 ||| t 5 5 4);
        let eo := (t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4);
        (t 0 0 5 &&& (eo ||| l0 ||| l1 ||| l2 ||| l3 ||| l4 ||| l5)) |||
        (eo &&& ((l0 &&& l1 &&& l2 &&& l3) |||
          (l0 &&& l1 &&& l2 &&& l4) |||
          (l0 &&& l1 &&& l2 &&& l5) |||
          (l0 &&& l1 &&& l3 &&& l4) |||
          (l0 &&& l1 &&& l3 &&& l5) |||
          (l0 &&& l1 &&& l4 &&& l5) |||
          (l0 &&& l2 &&& l3 &&& l4) |||
          (l0 &&& l2 &&& l3 &&& l5) |||
          (l0 &&& l2 &&& l4 &&& l5) |||
          (l0 &&& l3 &&& l4 &&& l5) |||
          (l1 &&& l2 &&& l3 &&& l4) |||
          (l1 &&& l2 &&& l3 &&& l5) |||
          (l1 &&& l2 &&& l4 &&& l5) |||
          (l1 &&& l3 &&& l4 &&& l5) |||
          (l2 &&& l3 &&& l4 &&& l5)))).testBit b = false ∧
      ∀ i k v, 0 < m.t l (p i) (p k) (p v) → (t i k v).testBit b = true := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (63 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (63 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> intro <;> assumption
  have run := L2b_aux98 5 656 63 63 (fun t =>
        let l0 := (t 0 0 1 ||| t 0 0 2 ||| t 0 0 3 ||| t 0 0 4);
        let l1 := (t 1 1 0 ||| t 1 1 2 ||| t 1 1 3 ||| t 1 1 5);
        let l2 := (t 2 2 0 ||| t 2 2 1 ||| t 2 2 4 ||| t 2 2 5);
        let l3 := (t 3 3 0 ||| t 3 3 1 ||| t 3 3 4 ||| t 3 3 5);
        let l4 := (t 4 4 0 ||| t 4 4 2 ||| t 4 4 3 ||| t 4 4 5);
        let l5 := (t 5 5 1 ||| t 5 5 2 ||| t 5 5 3 ||| t 5 5 4);
        let eo := (t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4);
        (t 0 0 5 &&& (eo ||| l0 ||| l1 ||| l2 ||| l3 ||| l4 ||| l5)) |||
        (eo &&& ((l0 &&& l1 &&& l2 &&& l3) |||
          (l0 &&& l1 &&& l2 &&& l4) |||
          (l0 &&& l1 &&& l2 &&& l5) |||
          (l0 &&& l1 &&& l3 &&& l4) |||
          (l0 &&& l1 &&& l3 &&& l5) |||
          (l0 &&& l1 &&& l4 &&& l5) |||
          (l0 &&& l2 &&& l3 &&& l4) |||
          (l0 &&& l2 &&& l3 &&& l5) |||
          (l0 &&& l2 &&& l4 &&& l5) |||
          (l0 &&& l3 &&& l4 &&& l5) |||
          (l1 &&& l2 &&& l3 &&& l4) |||
          (l1 &&& l2 &&& l3 &&& l5) |||
          (l1 &&& l2 &&& l4 &&& l5) |||
          (l1 &&& l3 &&& l4 &&& l5) |||
          (l2 &&& l3 &&& l4 &&& l5)))) L2b_aux300 hp h p hs ha hr
  exact run

theorem L2b_aux302 {S : Set PairTable} {P : PairTable} {m : Mix} (h : Fits S P m)
    (p : Perm) (i j : C) (hp : 0 < P (p i) (p j))
    (a b c d e f : C) (inj : Function.Injective ![a,b,c,d,e,f]) :
    ∃ F G : Slot → ℝ, (∑ l, m.w l * F l) = 2 / 3 ∧ (∑ l, m.w l * G l) = 1 / 3 ∧
    ∀ l, 0 < m.w l → ∀ (t : C → C → C → ℕ) (k : ℕ),
      (∀ x y z, 0 < m.t l (p x) (p y) (p z) → (t x y z).testBit k = true) →
      F l ≤ (if (t i j a ||| t i j b ||| t i j c ||| t i j d).testBit k then 1 else 0) ∧
      G l ≤ (if (t i j e ||| t i j f).testBit k then 1 else 0) := by
  let r (l : Slot) (v : C) := m.t l (p i) (p j) (p v) / P (p i) (p j)
  let F (l : Slot) := r l a + r l b + r l c + r l d
  let G (l : Slot) := r l e + r l f
  have avg (v : C) : (∑ l, m.w l * r l v) = 1 / 6 := L2a_aux6 h hp (p v)
  refine ⟨F,G,?_,?_,?_⟩
  · simp only [F,mul_add,Finset.sum_add_distrib,avg]
    norm_num
  · simp only [G,mul_add,Finset.sum_add_distrib,avg]
    norm_num
  intro l hl t k ht
  obtain ⟨h1,h2⟩ := h.2.2.1 l hl
  have nn (v : C) : 0 ≤ r l v := div_nonneg (h1.1 _ _ _) hp.le
  have total : F l + G l = 1 := by
    let g := (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)).trans p
    have su := g.sum_comp (m.t l (p i) (p j))
    rw [Fin.sum_univ_six] at su
    change _ = xy (m.t l) (p i) (p j) at su
    rw [h2] at su
    unfold F G r
    rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← add_assoc]
    exact (congrArg (fun z => z / P (p i) (p j)) su).trans (div_self hp.ne')
  have miss (v : C) (h0 : ¬ (t i j v).testBit k = true) : r l v ≤ 0 := by
    by_contra! hv
    apply h0
    apply ht
    have hv' := (lt_div_iff₀ hp).mp hv
    rwa [zero_mul] at hv'
  constructor
  · split
    · unfold G at total; linarith [nn e,nn f]
    next h0 =>
      simp only [Nat.testBit_or, Bool.or_eq_true, not_or] at h0
      unfold F
      linarith only [miss a h0.1.1.1,miss b h0.1.1.2,miss c h0.1.2,miss d h0.2]
  split
  · unfold F at total; linarith [nn a,nn b,nn c,nn d]
  next h0 =>
    simp only [Nat.testBit_or, Bool.or_eq_true, not_or] at h0
    unfold G
    linarith only [miss e h0.1,miss f h0.2]

theorem L2b_aux303 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 1 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (662 : ℕ).testBit (bitIndex i k) = true))
    (h05 : 0 < P (p 0) (p 5)) (h50 : 0 < P (p 5) (p 0)) (h5 : 0 < P (p 5) (p 5)) :
    False := by
  obtain ⟨h1,h4⟩ := L2b_aux160 hp h p hs h5
  obtain ⟨h2,h3⟩ := L2b_aux174 hp h p hs h1 h4 h5
  have h12 := L2b_aux188 hp h p hs h1 h2 h3 h4 h5
  obtain ⟨F,Fc,a,-,u⟩ := L2b_aux302 h p 0 5 h05 1 2 3 4 0 5 (by unfold Function.Injective; decide +kernel)
  obtain ⟨Gc,G,-,b,v⟩ := L2b_aux302 h p 5 5 h5 0 2 3 5 1 4 (by unfold Function.Injective; decide +kernel)
  let f (l : Slot) := F l + G l
  have bound (l : Slot) (hl : 0 < m.w l) :
      f l ≤ 1 ∧ (0 < m.t l (p 5) (p 0) (p 2) → f l ≤ 0) := by
    obtain ⟨t,k,hb,ht⟩ := h12 l hl
    have hu := (u l hl t k ht).1
    have hv := (v l hl t k ht).2
    unfold f
    generalize (t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4) = A at hu hb
    generalize (t 5 5 1 ||| t 5 5 4) = B at hv hb
    have hw := ht 5 0 2
    simp only [Nat.testBit_or,Nat.testBit_and] at hb
    cases ha : A.testBit k <;> cases hc : B.testBit k <;>
      simp [ha,hc] at hu hv hb <;> constructor
    all_goals first | linarith only [hu,hv] | intro pos; first | linarith only [hu,hv] | simp [hw pos] at hb
  have av : (∑ l, m.w l * f l) = 1 := by
    simp only [f,mul_add,Finset.sum_add_distrib,a,b]; norm_num
  obtain ⟨l,hl,hx⟩ := L2a_aux5 h h50 (p 2)
  linarith only [(bound l hl).2 hx,L2b_aux5 h.1 h.2.1 (fun i hi => (bound i hi).1) av l hl]

theorem L2b_aux304 (a b c d e f g h : Bool)
    (hb : ((h && (g || a || b || c || d || e || f)) ||
      (g && ((a && b && c && d) ||
          (a && b && c && e) ||
          (a && b && c && f) ||
          (a && b && d && e) ||
          (a && b && d && f) ||
          (a && b && e && f) ||
          (a && c && d && e) ||
          (a && c && d && f) ||
          (a && c && e && f) ||
          (a && d && e && f) ||
          (b && c && d && e) ||
          (b && c && d && f) ||
          (b && c && e && f) ||
          (b && d && e && f) ||
          (c && d && e && f)))) = false) :
    let n (x : Bool) : ℕ := if x then 1 else 0
    let s := n a + n b + n c + n d + n e + n f + 3 * n g
    s ≤ 6 ∧ (h = true → s = 0) := by
  revert a b c d e f g h
  decide +kernel

theorem L2b_aux305 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 5 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (656 : ℕ).testBit (bitIndex i k) = true))
    (h05 : 0 < P (p 0) (p 5)) (h0 : 0 < P (p 0) (p 0)) (h1 : 0 < P (p 1) (p 1))
    (h2 : 0 < P (p 2) (p 2)) (h3 : 0 < P (p 3) (p 3)) (h4 : 0 < P (p 4) (p 4))
    (h5 : 0 < P (p 5) (p 5)) : False := by
  have test := L2b_aux301 hp h p hs h0 h1 h2 h3 h4 h5
  obtain ⟨F0,_G0,a0,-,u0⟩ := L2b_aux302 h p 0 0 h0 1 2 3 4 0 5 (by unfold Function.Injective; decide +kernel)
  obtain ⟨F1,_G1,a1,-,u1⟩ := L2b_aux302 h p 1 1 h1 0 2 3 5 1 4 (by unfold Function.Injective; decide +kernel)
  obtain ⟨F2,_G2,a2,-,u2⟩ := L2b_aux302 h p 2 2 h2 0 1 4 5 2 3 (by unfold Function.Injective; decide +kernel)
  obtain ⟨F3,_G3,a3,-,u3⟩ := L2b_aux302 h p 3 3 h3 0 1 4 5 3 2 (by unfold Function.Injective; decide +kernel)
  obtain ⟨F4,_G4,a4,-,u4⟩ := L2b_aux302 h p 4 4 h4 0 2 3 5 4 1 (by unfold Function.Injective; decide +kernel)
  obtain ⟨F5,_G5,a5,-,u5⟩ := L2b_aux302 h p 5 5 h5 1 2 3 4 5 0 (by unfold Function.Injective; decide +kernel)
  obtain ⟨F6,_G6,a6,-,u6⟩ := L2b_aux302 h p 0 5 h05 1 2 3 4 0 5 (by unfold Function.Injective; decide +kernel)
  let f (l : Slot) := F0 l + F1 l + F2 l + F3 l + F4 l + F5 l + 3 * F6 l
  have bound (l : Slot) (hl : 0 < m.w l) :
      f l ≤ 6 ∧ (0 < m.t l (p 0) (p 0) (p 5) → f l ≤ 0) := by
    obtain ⟨t,k,hb,ht⟩ := test l hl
    have v0 := (u0 l hl t k ht).1
    let l0 := t 0 0 1 ||| t 0 0 2 ||| t 0 0 3 ||| t 0 0 4
    have v1 := (u1 l hl t k ht).1
    let l1 := t 1 1 0 ||| t 1 1 2 ||| t 1 1 3 ||| t 1 1 5
    have v2 := (u2 l hl t k ht).1
    let l2 := t 2 2 0 ||| t 2 2 1 ||| t 2 2 4 ||| t 2 2 5
    have v3 := (u3 l hl t k ht).1
    let l3 := t 3 3 0 ||| t 3 3 1 ||| t 3 3 4 ||| t 3 3 5
    have v4 := (u4 l hl t k ht).1
    let l4 := t 4 4 0 ||| t 4 4 2 ||| t 4 4 3 ||| t 4 4 5
    have v5 := (u5 l hl t k ht).1
    let l5 := t 5 5 1 ||| t 5 5 2 ||| t 5 5 3 ||| t 5 5 4
    have v6 := (u6 l hl t k ht).1
    let l6 := t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4
    change ((t 0 0 5 &&& (l6 ||| l0 ||| l1 ||| l2 ||| l3 ||| l4 ||| l5)) |||
      (l6 &&& ((l0 &&& l1 &&& l2 &&& l3) |||
        (l0 &&& l1 &&& l2 &&& l4) |||
        (l0 &&& l1 &&& l2 &&& l5) |||
        (l0 &&& l1 &&& l3 &&& l4) |||
        (l0 &&& l1 &&& l3 &&& l5) |||
        (l0 &&& l1 &&& l4 &&& l5) |||
        (l0 &&& l2 &&& l3 &&& l4) |||
        (l0 &&& l2 &&& l3 &&& l5) |||
        (l0 &&& l2 &&& l4 &&& l5) |||
        (l0 &&& l3 &&& l4 &&& l5) |||
        (l1 &&& l2 &&& l3 &&& l4) |||
        (l1 &&& l2 &&& l3 &&& l5) |||
        (l1 &&& l2 &&& l4 &&& l5) |||
        (l1 &&& l3 &&& l4 &&& l5) |||
        (l2 &&& l3 &&& l4 &&& l5)))).testBit k = false at hb
    simp only [Nat.testBit_or,Nat.testBit_and] at hb
    have hh := L2b_aux304 (l0.testBit k) (l1.testBit k) (l2.testBit k) (l3.testBit k) (l4.testBit k) (l5.testBit k) (l6.testBit k) ((t 0 0 5).testBit k) hb
    let n (x : Bool) : ℕ := if x then 1 else 0
    let s := n (l0.testBit k) + n (l1.testBit k) + n (l2.testBit k) + n (l3.testBit k) +
      n (l4.testBit k) + n (l5.testBit k) + 3 * n (l6.testBit k)
    have hf : f l ≤ (s : ℝ) := by
      unfold f s
      push_cast
      have cr (b : Bool) : ((n b : ℕ) : ℝ) = if b then 1 else 0 := by cases b <;> simp [n]
      simp only [cr]
      unfold l0 l1 l2 l3 l4 l5 l6
      linarith only [v0,v1,v2,v3,v4,v5,v6]
    change s ≤ 6 ∧ ((t 0 0 5).testBit k = true → s = 0) at hh
    refine ⟨hf.trans (by exact_mod_cast hh.1), fun he => ?_⟩
    rwa [hh.2 (ht 0 0 5 he),Nat.cast_zero] at hf
  have av : (∑ l, m.w l * f l) = 6 := by
    have eq (l : Slot) : m.w l * (3 * F6 l) = 3 * (m.w l * F6 l) := by ring
    simp only [f,mul_add,eq,Finset.sum_add_distrib,← Finset.mul_sum,a0,a1,a2,a3,a4,a5,a6]
    norm_num
  obtain ⟨l,hl,hx⟩ := L2a_aux5 h h0 (p 5)
  linarith only [(bound l hl).2 hx,L2b_aux5 h.1 h.2.1 (fun i hi => (bound i hi).1) av l hl]

theorem L2b_aux306 {P : PairTable} {a : ℕ} (hp : Doubly P) {p : Perm}
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ a.testBit (bitIndex i k) = true))
    (x y : C) (one : ∀ z : C, x ≠ z →
      a.testBit (bitIndex (min x z) (max x z)) = true → z = y) :
    ∀ v, Edge P (p x) v → v = p y := by
  intro v he
  obtain ⟨z,rfl⟩ := p.surjective v
  have hn : x ≠ z := fun hz => he.1 (congrArg p hz)
  exact congrArg p (one z hn ((L2b_aux7 hp p a hs hn).mp he))

theorem L2b_aux307 {P : PairTable} {a : ℕ} (hp : Doubly P) {p : Perm}
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ a.testBit (bitIndex i k) = true))
    (x y u : C) (one : ∀ z : C, x ≠ z →
      a.testBit (bitIndex (min x z) (max x z)) = true → z = y)
    (bit : x ≠ y ∧ y ≠ u ∧ u ≠ x ∧
      a.testBit (bitIndex (min x y) (max x y)) = true ∧
      a.testBit (bitIndex (min y u) (max y u)) = true) : 0 < P (p x) (p x) := by
  obtain ⟨h1,h2,h3,b1,b2⟩ := bit
  exact L2b_aux4 hp ((L2b_aux7 hp p a hs h1).mpr b1) (L2b_aux306 hp hs _ _ one)
    ((L2b_aux7 hp p a hs h2).mpr b2) (p.injective.ne h3)

theorem L2b_aux308 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 0 Q} P m) (s : Shape P 760) : False := by
  obtain ⟨p,hs⟩ := s
  have h5 := L2b_aux307 hp hs 5 0 4 (by decide) (by decide)
  obtain ⟨h2,h3⟩ := L2b_aux122 hp h p hs h5
  exact L2b_aux146 hp h p hs h2 h3 h5 h5

theorem L2b_aux309 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 1 Q} P m) (s : Shape P 662) : False := by
  obtain ⟨p,hs⟩ := s
  have h5 := L2b_aux307 hp hs 5 0 2 (by decide) (by decide)
  obtain ⟨h50,h05⟩ := L2b_aux3 hp (L2a_aux3 ((hs 0 5 (by decide)).mpr (by decide)))
    (L2b_aux306 hp hs 5 0 (by decide))
  exact L2b_aux303 hp h p hs h05 h50 h5

theorem L2b_aux310 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 2 Q} P m) (s : Shape P 692) : False := by
  obtain ⟨p,hs⟩ := s
  have h4 := L2b_aux307 hp hs 4 1 2 (by decide) (by decide)
  have h5 := L2b_aux307 hp hs 5 0 3 (by decide) (by decide)
  exact L2b_aux202 hp h p hs h4 h5 h4

theorem L2b_aux311 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 3 Q} P m) (s : Shape P 657) : False := by
  obtain ⟨p,hs⟩ := s
  have h4 := L2b_aux307 hp hs 4 1 0 (by decide) (by decide)
  have h5 := L2b_aux307 hp hs 5 0 1 (by decide) (by decide)
  obtain ⟨h2,h3⟩ := L2b_aux211 hp h p hs h4 h5
  have h0 : ¬ 0 < P (p 0) (p 0) := fun he => L2b_aux220 hp h p hs he h2 h3 h4 h5 h4
  have h1 : ¬ 0 < P (p 1) (p 1) := fun he => L2b_aux229 hp h p hs he h2 h3 h4 h5 h5
  exact L2b_aux238 hp h p hs h0 h1 h2 h3 h4 h5 h4

theorem L2b_aux312 {P : PairTable} {a : ℕ} (hp : Doubly P) {p : Perm}
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ a.testBit (bitIndex i k) = true))
    (q : Perm) (hq : ∀ i k : C, i < k →
      a.testBit (bitIndex (min (q i) (q k)) (max (q i) (q k))) = a.testBit (bitIndex i k)) :
    ∀ i k : C, i < k → (Edge P ((q.trans p) i) ((q.trans p) k) ↔
      a.testBit (bitIndex i k) = true) := by
  intro i k hik
  exact (L2b_aux7 hp p a hs (q.injective.ne hik.ne)).trans (by rw [hq i k hik])

theorem L2b_aux313 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 4 Q} P m) (s : Shape P 920) : NoLoops P := by
  have pair (p : Perm) (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔
      (920 : ℕ).testBit (bitIndex i k) = true)) (h0 : 0 < P (p 0) (p 0))
      (h4 : 0 < P (p 4) (p 4)) : False := by
    obtain ⟨h2,h3⟩ := L2b_aux247 hp h p hs
    obtain ⟨h1,h5⟩ := L2b_aux256 hp h p hs h0 h2 h3 h4
    exact L2b_aux265 hp h p hs h0 h1 h2 h3 h4 h5 h0
  have first (p : Perm) (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔
      (920 : ℕ).testBit (bitIndex i k) = true)) (h0 : 0 < P (p 0) (p 0)) : False := by
    obtain ⟨h2,h3⟩ := L2b_aux247 hp h p hs
    have h5 : ¬ 0 < P (p 5) (p 5) :=
      pair _ (L2b_aux312 hp hs (Equiv.swap 4 5) (by decide +kernel)) h0
    exact L2b_aux274 hp h p hs h0 h2 h3 (pair p hs h0) h5 h0
  obtain ⟨p,hs⟩ := s
  intro x
  apply le_antisymm _ (hp.1 _ _)
  apply not_lt.mp
  obtain ⟨i,rfl⟩ := p.surjective x
  obtain ⟨h2,h3⟩ := L2b_aux247 hp h p hs
  let flip : Perm := (Equiv.swap 0 4).trans (Equiv.swap 1 5)
  fin_cases i
  · exact first p hs
  · exact first _ (L2b_aux312 hp hs (Equiv.swap 0 1) (by decide +kernel))
  · exact h2
  · exact h3
  · exact first _ (L2b_aux312 hp hs flip (by decide +kernel))
  · exact first _ (L2b_aux312 hp hs (flip.trans (Equiv.swap 4 5)) (by decide +kernel))

theorem L2b_aux314 {P : PairTable} (hp : Doubly P) {x y : C} (e : Edge P x y)
    (alone : ∀ v, Edge P y v → v = x) (loop : 0 < P x x) : 0 < P y y := by
  obtain ⟨v,hv,he⟩ := L2b_aux2 hp loop _ e.1.symm
  by_cases h : y = v
  · rwa [← h] at he
  exact (hv (alone v ⟨h,add_pos_of_pos_of_nonneg he (hp.1 _ _)⟩)).elim

theorem L2b_aux315 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 5 Q} P m) (s : Shape P 656) : NoLoops P := by
  have first (p : Perm) (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔
      (656 : ℕ).testBit (bitIndex i k) = true)) (h0 : 0 < P (p 0) (p 0)) : False := by
    have e05 := (hs 0 5 (by decide)).mpr (by decide)
    have e14 := (hs 1 4 (by decide)).mpr (by decide)
    have e23 := (hs 2 3 (by decide)).mpr (by decide)
    have h05 := (L2b_aux3 hp e05 (L2b_aux306 hp hs 0 5 (by decide))).1
    have h5 := L2b_aux314 hp e05 (L2b_aux306 hp hs 5 0 (by decide)) h0
    have h1 : 0 < P (p 1) (p 1) := by
      by_contra hn
      exact L2b_aux292 hp h p hs h0 hn
        (fun hh => hn (L2b_aux314 hp (L2a_aux3 e14) (L2b_aux306 hp hs 1 4 (by decide)) hh)) h5 h0
    have h2 : 0 < P (p 2) (p 2) := by
      by_contra hn
      exact L2b_aux283 hp h p hs h0 hn
        (fun hh => hn (L2b_aux314 hp (L2a_aux3 e23) (L2b_aux306 hp hs 2 3 (by decide)) hh)) h5 h0
    have h4 := L2b_aux314 hp e14 (L2b_aux306 hp hs 4 1 (by decide)) h1
    have h3 := L2b_aux314 hp e23 (L2b_aux306 hp hs 3 2 (by decide)) h2
    exact L2b_aux305 hp h p hs h05 h0 h1 h2 h3 h4 h5
  obtain ⟨p,hs⟩ := s
  intro x
  apply le_antisymm _ (hp.1 _ _)
  apply not_lt.mp
  obtain ⟨i,rfl⟩ := p.surjective x
  fin_cases i
  · exact first p hs
  · exact first _ (L2b_aux312 hp hs ((Equiv.swap 0 1).trans (Equiv.swap 5 4)) (by decide +kernel))
  · exact first _ (L2b_aux312 hp hs ((Equiv.swap 0 2).trans (Equiv.swap 5 3)) (by decide +kernel))
  · exact first _ (L2b_aux312 hp hs ((Equiv.swap 0 3).trans (Equiv.swap 5 2)) (by decide +kernel))
  · exact first _ (L2b_aux312 hp hs ((Equiv.swap 0 4).trans (Equiv.swap 5 1)) (by decide +kernel))
  · exact first _ (L2b_aux312 hp hs (Equiv.swap 0 5) (by decide +kernel))

theorem L2b {P : PairTable} {m : Mix} {j : ℕ} (hj : j < 6) (hp : Candidate j P)
    (h : Fits {Q | Candidate j Q} P m) : Candidate (j+1) P := by
  refine ⟨hp.1, ?_⟩
  rcases hp.2 with hi | ⟨hs,hn⟩ | ⟨hs,hn⟩ | hd | ⟨hj',hs⟩ | ⟨hj',hs⟩ | ⟨hj',hs⟩ | ⟨hj',hs⟩
  · exact Or.inl hi
  · refine Or.inr (Or.inl ⟨hs,fun hl => ?_⟩)
    have eq : j = 5 := by omega
    subst j
    exact L2b_aux315 hp.1 h hs
  · refine Or.inr (Or.inr (Or.inl ⟨hs,fun hl => ?_⟩))
    by_cases he : 5 ≤ j
    · exact hn he
    have eq : j = 4 := by omega
    subst j
    exact L2b_aux313 hp.1 h hs
  · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
  · have eq : j = 0 := by omega
    subst j
    exact (L2b_aux308 hp.1 h hs).elim
  · by_cases he : j = 1
    · subst j; exact (L2b_aux309 hp.1 h hs).elim
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,hs⟩)))))
  · by_cases he : j = 2
    · subst j; exact (L2b_aux310 hp.1 h hs).elim
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,hs⟩))))))
  by_cases he : j = 3
  · subst j; exact (L2b_aux311 hp.1 h hs).elim
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,hs⟩))))))

def marked (a : ℕ) (i j : C) : Bool :=
  decide (i ≠ j) && a.testBit (bitIndex (min i j) (max i j))

set_option maxHeartbeats 2000000 in
theorem noThree :
    ∀ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905] : List ℕ),
    ∀ i j : C, marked a i j = true →
    ∀ k l : C, k ≠ i → k ≠ j → l ≠ i → l ≠ j → marked a k l = true →
    ∀ m r : C, m ≠ i → m ≠ j → m ≠ k → m ≠ l →
      r ≠ i → r ≠ j → r ≠ k → r ≠ l → marked a m r ≠ true := by
  decide +kernel

theorem insideNotPM {P : PairTable} (h : Inside P) : ¬ PM P := by
  obtain ⟨a, ha, p, hp⟩ := h
  rintro ⟨f, h1, h2, h3⟩
  let g := f.trans p.symm
  have mark (i j : C) (hne : i ≠ j) (hed : 0 < P (f i) (f j) + P (f j) (f i)) :
      marked a (g i) (g j) = true := by
    have ho (u : C) : p (g u) = f u := p.apply_symm_apply _
    rcases lt_or_gt_of_ne (g.injective.ne hne) with hl | hl
    · have hh := (hp _ _ hl).mp (by rw [ho, ho]; exact ⟨f.injective.ne hne, hed⟩)
      simp [marked, hl.ne, min_eq_left hl.le, max_eq_right hl.le, hh]
    · have hh := (hp _ _ hl).mp (by
        rw [ho, ho]
        exact ⟨f.injective.ne hne.symm, by rwa [add_comm]⟩)
      simp [marked, hl.ne', min_eq_right hl.le, max_eq_left hl.le, hh]
  apply noThree _ ha _ _ (mark 0 1 (by decide) h1) _ _ _ _ _ _ (mark 2 3 (by decide) h2)
    _ _ _ _ _ _ _ _ _ _ (mark 4 5 (by decide) h3) <;> exact g.injective.ne (by decide)

def leftTriple : Finset C := Finset.univ.filter fun i => i.val < 3

theorem crossLaw {P : PairTable} (hnn : Doubly P) (h : Across P) (hz : NoLoops P) :
    PM P ∧ ∃ B : Finset C, B.card = 3 ∧ Respects B P := by
  obtain ⟨a, ha, p, hp⟩ := h
  obtain ⟨across, e05, cases'⟩ := crossCodes _ ha
  have pm : PM P := by
    have e := ((hp 0 5 (by decide)).mpr e05).2
    rcases cases' with h | h
    · let f : C → C := ![0,5,1,4,2,3]
      have hin : Function.Injective f := by
        unfold Function.Injective f
        decide +kernel
      exact ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin)).trans p, e,
        ((hp 1 4 (by decide)).mpr h.1).2, ((hp 2 3 (by decide)).mpr h.2).2⟩
    · let f : C → C := ![0,5,1,3,2,4]
      have hin : Function.Injective f := by
        unfold Function.Injective f
        decide +kernel
      exact ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin)).trans p, e,
        ((hp 1 3 (by decide)).mpr h.1).2, ((hp 2 4 (by decide)).mpr h.2).2⟩
  refine ⟨pm, leftTriple.image p, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ p.injective]
    decide +kernel
  have mem (i : C) : p i ∈ leftTriple.image p ↔ i.val < 3 := by
    simp [Finset.mem_image, p.injective.eq_iff, leftTriple]
  intro i j hij
  obtain ⟨x, rfl⟩ := p.surjective i
  obtain ⟨y, rfl⟩ := p.surjective j
  rw [mem, mem]
  have hne : x ≠ y := by
    rintro rfl
    rw [hz] at hij
    exact lt_irrefl 0 hij
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := across _ _ hlt ((hp _ _ hlt).mp
      ⟨p.injective.ne hne, add_pos_of_pos_of_nonneg hij (hnn.1 _ _)⟩)
    simp [pm, h1.1, not_lt.mpr h1.2]
  · have h1 := across _ _ hlt ((hp _ _ hlt).mp
      ⟨p.injective.ne hne.symm, add_pos_of_nonneg_of_pos (hnn.1 _ _) hij⟩)
    simp [pm, h1.1, not_lt.mpr h1.2]

theorem L2c {P : PairTable} (hp : Candidate 6 P) :
    ((PM P ∧ Across P) ∨ (¬ PM P ∧ Inside P)) ∧
    (PM P → (∀ i, P i i = 0) ∧ ∃ B : Finset C, B.card = 3 ∧ Respects B P) := by
  have aux (ha : Across P) (hz : NoLoops P) :=
    And.intro (And.intro (crossLaw hp.1 ha hz).1 ha) (And.intro hz (crossLaw hp.1 ha hz).2)
  rcases hp.2 with hi | h | h | h | h | h | h | h
  · exact ⟨Or.inr ⟨insideNotPM hi, hi⟩, fun h => (insideNotPM hi h).elim⟩
  · have hw := aux ⟨656, by decide, h.1⟩ (h.2 le_rfl)
    exact ⟨Or.inl hw.1, fun _ => hw.2⟩
  · have hw := aux ⟨920, by decide, h.1⟩ (h.2 (by decide))
    exact ⟨Or.inl hw.1, fun _ => hw.2⟩
  · obtain ⟨⟨a, ha, hw⟩, hz⟩ := h
    have h1 := aux ⟨a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha), hw⟩ hz
    exact ⟨Or.inl h1.1, fun _ => h1.2⟩
  all_goals omega

-- Coprime periods let one bit position select both labelled graphs.
theorem L2d_slot (q r : Fin 1241) :
    ∃ n : ℕ, n < 1241 * 1242 ∧
      (∃ k : ℕ, k < 2^11 ∧ n = k * 1241 + q.val) ∧
      (∃ k : ℕ, k < 2^11 ∧ n = k * 1242 + r.val) := by
  have := q.isLt
  have := r.isLt
  by_cases h : r.val ≤ q.val
  · exact ⟨(q.val - r.val) * 1241 + q.val, by omega,
      ⟨q.val - r.val, by norm_num; omega, rfl⟩,
      ⟨q.val - r.val, by norm_num; omega, by omega⟩⟩
  exact ⟨(q.val + 1242 - r.val) * 1241 + q.val, by omega,
    ⟨q.val + 1242 - r.val, by norm_num; omega, rfl⟩,
    ⟨q.val + 1241 - r.val, by norm_num; omega, by omega⟩⟩

theorem L2d_pack (d x i n : ℕ) (hi : i < d)
    (h : ∃ k : ℕ, k < 2^11 ∧ n = k * d + i) :
    let grid := Nat.rec (motive := fun _ => ℕ) (x % 2^d)
      (fun k f => f ||| (f <<< (2^k * d)))
    (grid 11).testBit n = x.testBit i := by
  intro grid
  have spec (k : ℕ) : grid k < 2^(2^k * d) ∧
      ∀ u : ℕ, u < 2^k → (grid k).testBit (u * d + i) = x.testBit i := by
    induction k with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul]
      constructor
      · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
      intro u hu
      have : u = 0 := by omega
      subst u
      rw [Nat.zero_mul, Nat.zero_add]
      change (x % 2^d).testBit i = _
      simp [Nat.testBit_mod_two_pow, hi]
    | succ k ih =>
      have eq : grid (k+1) = grid k ||| (grid k <<< (2^k * d)) := rfl
      rw [eq, Nat.pow_succ 2 k, Nat.mul_two, Nat.add_mul]
      constructor
      · exact Nat.or_lt_two_pow
          (Nat.lt_of_lt_of_le ih.1 (Nat.pow_le_pow_right (by decide) (by omega)))
          (Nat.shiftLeft_lt ih.1)
      intro u hu
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hlo : u < 2^k
      · have ht := Nat.mul_le_mul_right d hlo
        rw [Nat.succ_mul] at ht
        have hlt : u * d + i < 2^k * d := by omega
        simp [ih.2 u hlo, not_le.mpr hlt]
      have ht := Nat.mul_le_mul_right d (Nat.le_of_not_lt hlo)
      have hge : u * d + i ≥ 2^k * d := by omega
      have hzero := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le ih.1 (Nat.pow_le_pow_right (by decide) hge))
      have heq : u * d + i - 2^k * d = (u - 2^k) * d + i := by
        rw [Nat.mul_sub_right_distrib]
        omega
      rw [hzero, heq, ih.2 _ (by omega)]
      simp [hge]
  obtain ⟨k, hk, rfl⟩ := h
  exact (spec 11).2 k hk

-- If S and T have the same size, a positive entry entering T from
-- outside S forces a positive entry leaving S for the complement of T.
theorem L2d_rect {P : PairTable} (hp : Doubly P) (g : Perm)
    (s t : Finset C) (hst : s.card = t.card)
    (i j : C) (pos : 0 < P (g i) (g j)) (hi : i ∉ s) (hj : j ∈ t) :
    ∃ u ∈ s, ∃ v ∉ t, 0 < P (g u) (g v) := by
  by_contra! h
  have cols (v : C) : ∑ u, P (g u) (g v) = 1 :=
    (Equiv.sum_comp g (fun k => P k (g v))).trans (hp.2.2 _)
  have rows (u : C) : ∑ v, P (g u) (g v) = 1 :=
    (Equiv.sum_comp g (P (g u))).trans (hp.2.1 _)
  have full (u : C) (hu : u ∈ s) : ∑ v ∈ t, P (g u) (g v) = 1 := by
    rw [← rows u]
    calc
      _ = ∑ v, if v ∈ t then P (g u) (g v) else 0 := by simp [Finset.sum_ite_mem]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        split
        · rfl
        · exact le_antisymm (hp.1 _ _) (h u hu v ‹_›)
  have low (v : C) : (∑ u ∈ s, P (g u) (g v)) + P (g i) (g v) ≤ 1 := by
    rw [← cols v]
    calc
      _ = ∑ u ∈ insert i s, P (g u) (g v) := by rw [Finset.sum_insert hi, add_comm]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => hp.1 _ _)
  have lt := Finset.sum_lt_sum (s := t)
    (fun v _ => show (∑ u ∈ s, P (g u) (g v)) ≤ 1 by linarith [low v, hp.1 (g i) (g v)])
    ⟨j, hj, by linarith [low j]⟩
  rw [Finset.sum_comm] at lt
  have eq : (∑ u ∈ s, ∑ v ∈ t, P (g u) (g v)) = ∑ _ ∈ s, (1 : ℝ) :=
    Finset.sum_congr rfl full
  rw [eq, Finset.sum_const, Finset.sum_const, hst] at lt
  exact lt_irrefl _ lt

theorem L2d_edge {P : PairTable} {a : ℕ} {f : Perm}
    (h : ∀ i j : C, i < j → (Edge P (f i) (f j) ↔ a.testBit (bitIndex i j) = true))
    (i j : C) : Edge P (f i) (f j) ↔ marked a i j = true := by
  by_cases hh : i = j
  · subst j
    simp [marked, Edge]
  rcases lt_or_gt_of_ne hh with lt | lt
  · simp [h _ _ lt, marked, hh, min_eq_left lt.le, max_eq_right lt.le]
  have eq : Edge P (f i) (f j) ↔ Edge P (f j) (f i) := by
    unfold Edge
    rw [add_comm, ne_comm]
  rw [eq]
  simp [h _ _ lt, marked, hh, min_eq_right lt.le, max_eq_left lt.le]

theorem L2d_link {T : Cube} (h : ∀ i j k, 0 ≤ T i j k) :
    (∀ i j, 0 < xy T i j → ∃ k, 0 < xz T i k ∧ 0 < yz T j k) ∧
    (∀ i k, 0 < xz T i k → ∃ j, 0 < xy T i j ∧ 0 < yz T j k) ∧
    (∀ j k, 0 < yz T j k → ∃ i, 0 < xy T i j ∧ 0 < xz T i k) := by
  have all (i j k) (ht : 0 < T i j k) :
      0 < xy T i j ∧ 0 < xz T i k ∧ 0 < yz T j k :=
    ⟨Finset.sum_pos' (fun u _ => h i j u) ⟨_, Finset.mem_univ k, ht⟩,
     Finset.sum_pos' (fun u _ => h i u k) ⟨_, Finset.mem_univ j, ht⟩,
     Finset.sum_pos' (fun u _ => h u j k) ⟨_, Finset.mem_univ i, ht⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    obtain ⟨k, _, hk⟩ := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
      (fun k _ => h i j k)).mp hij
    exact ⟨k, (all i j k hk).2⟩
  · intro i k hik
    obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
      (fun j _ => h i j k)).mp hik
    exact ⟨j, (all i j k hj).1, (all i j k hj).2.2⟩
  · intro j k hjk
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
      (fun i _ => h i j k)).mp hjk
    exact ⟨i, (all i j k hi).1, (all i j k hi).2.1⟩

theorem L2d_bits {α : Type} (ls : List α) (f : α → ℕ) (n : ℕ) :
    (ls.foldr (fun v t => f v ||| t) 0).testBit n = true ↔
      ∃ v ∈ ls, (f v).testBit n = true := by
  induction ls with
  | nil => simp
  | cons a l ih => simp [Nat.testBit_or, ih]

theorem L2d_any (f : C → ℕ) (n : ℕ) :
    (f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5).testBit n = true ↔
      ∃ i, (f i).testBit n = true := by
  simp only [Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro (((((h|h)|h)|h)|h)|h) <;> exact ⟨_, h⟩
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi <;> tauto

theorem L2d_not {n U : ℕ} (hu : U.testBit n = true) (x : ℕ) :
    (U ^^^ x).testBit n = true ↔ ¬ x.testBit n = true := by
  rw [Nat.testBit_xor, hu]
  cases x.testBit n <;> decide

-- A candidate edge needs at least one orientation. In that orientation
-- it has a common third colour, and so does each required rectangle exit.
set_option maxHeartbeats 2000000 in
theorem L2d_feasible {P : PairTable} (hp : Doubly P) (g : Perm)
    (G W X Y : C → C → ℕ) (ls : List (ℕ × ℕ)) (U n : ℕ) (hu : U.testBit n = true)
    (hl : ∀ v ∈ ls, (Finset.univ.filter (fun i : C => v.1.testBit i.val = true)).card =
      (Finset.univ.filter (fun i : C => v.2.testBit i.val = true)).card)
    (he : ∀ i j, (G i j).testBit n = true ↔ Edge P (g i) (g j))
    (hc : ∀ i j, 0 < P (g i) (g j) → (W i j).testBit n = true ∧
      ∃ k, (X i k).testBit n = true ∧ (Y j k).testBit n = true) :
    let neg := fun t : ℕ => U ^^^ t
    let any6 := fun f : C → ℕ => f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
    let pos := fun i j => W i j &&& any6 (fun k => X i k &&& Y j k)
    let exit := fun (v : ℕ × ℕ) => any6 fun i =>
      if v.1.testBit i.val then
        any6 (fun j => if v.2.testBit j.val then 0 else pos i j)
      else 0
    let can := fun (i j : C) => pos i j &&&
      neg (ls.foldr (fun v t =>
        (if v.1.testBit i.val || !(v.2.testBit j.val) then 0 else neg (exit v)) ||| t) 0)
    ¬ (any6 fun i => any6 fun j => G i j &&& neg (can i j ||| can j i)).testBit n = true := by
  intro neg any6 pos exit can
  have join (f : C → ℕ) : (any6 f).testBit n = true ↔ ∃ i, (f i).testBit n = true :=
    L2d_any f n
  have inv (x : ℕ) : (neg x).testBit n = true ↔ ¬ x.testBit n = true := L2d_not hu x
  have hpos (i j) (hij : 0 < P (g i) (g j)) : (pos i j).testBit n = true := by
    obtain ⟨h, k, hk, hk'⟩ := hc i j hij
    unfold pos
    rw [Nat.testBit_and, Bool.and_eq_true, join (fun k => X i k &&& Y j k)]
    exact ⟨h, k, by rw [Nat.testBit_and, Bool.and_eq_true]; exact ⟨hk, hk'⟩⟩
  have hcan (i j) (hij : 0 < P (g i) (g j)) : (can i j).testBit n = true := by
    unfold can
    rw [Nat.testBit_and, Bool.and_eq_true, inv]
    refine ⟨hpos i j hij, ?_⟩
    intro hbad
    obtain ⟨v, hv, hc'⟩ := (L2d_bits ls (fun v =>
      if v.1.testBit i.val || !(v.2.testBit j.val) then 0 else neg (exit v)) n).mp hbad
    by_cases hi : v.1.testBit i.val = true
    · simp [hi] at hc'
    by_cases hj : v.2.testBit j.val = true
    · simp [hi, hj] at hc'
      apply (inv _).mp hc'
      obtain ⟨x, hx, y, hy, hx'⟩ := L2d_rect hp g _ _ (hl v hv) i j hij (by simp [hi])
        (by simp [hj])
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      unfold exit
      apply (join (fun u => if v.1.testBit u.val then
        any6 (fun w => if v.2.testBit w.val then 0 else pos u w) else 0)).mpr
      refine ⟨x, ?_⟩
      rw [if_pos hx, join (fun w => if v.2.testBit w.val then 0 else pos x w)]
      exact ⟨y, by rw [if_neg hy]; exact hpos x y hx'⟩
    · simp [hj] at hc'
  intro hbad
  obtain ⟨i, hi⟩ := (join (fun i => any6 fun j => G i j &&& neg (can i j ||| can j i))).mp hbad
  obtain ⟨j, hj⟩ := (join (fun j => G i j &&& neg (can i j ||| can j i))).mp hi
  rw [Nat.testBit_and, Bool.and_eq_true, he, inv, Nat.testBit_or, Bool.or_eq_true] at hj
  apply hj.2
  have h := hj.1.2
  by_cases h' : 0 < P (g i) (g j)
  · exact Or.inl (hcan i j h')
  exact Or.inr (hcan j i (by linarith))

theorem L2d_marked {P : PairTable} (h : Shape P 656) : PM P := by
  obtain ⟨p, hp⟩ := h
  let f : C → C := ![0,5,1,4,2,3]
  have hi : Function.Injective f := by
    unfold Function.Injective f
    decide +kernel
  exact ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)).trans p,
    ((hp 0 5 (by decide)).mpr (by decide)).2, ((hp 1 4 (by decide)).mpr (by decide)).2,
    ((hp 2 3 (by decide)).mpr (by decide)).2⟩

theorem L2d_label {P : PairTable} (hp : Candidate 6 P) :
    ∃ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905,656,920,1880,1884,2012,4060] : List ℕ),
      Shape P a ∧ (PM P ↔ a ∈ ([656,920,1880,1884,2012,4060] : List ℕ)) ∧
      (Small P ↔ a ∈ ([0,36,5905] : List ℕ)) ∧ (Shape P 656 → a = 656) := by
  have dis : ∀ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905] : List ℕ),
      a ∉ ([656,920,1880,1884,2012,4060] : List ℕ) := by decide
  by_cases hs : Small P
  · have small : ∃ a ∈ ([0,36,5905] : List ℕ), Shape P a := by
      rcases hs with h|h|h
      · exact ⟨0, by decide, h⟩
      · exact ⟨36, by decide, h⟩
      · exact ⟨5905, by decide, h⟩
    obtain ⟨a, ha, h⟩ := small
    have hi : a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905] : List ℕ) := by
      simp at ha
      rcases ha with rfl|rfl|rfl <;> decide
    have hn := insideNotPM (P := P) ⟨a, hi, h⟩
    refine ⟨a, ?_, h, by simp [hn, dis a hi], by simp [hs, ha], fun h' => (hn (L2d_marked h')).elim⟩
    exact List.mem_append_left [656,920,1880,1884,2012,4060] hi
  by_cases hm : Shape P 656
  · exact ⟨656, by decide, hm, by simp [L2d_marked hm], by simp [hs], fun _ => rfl⟩
  have avoid (a : ℕ) (h : Shape P a) : a ∉ ([0,36,5905] : List ℕ) := by
    simp
    exact ⟨fun hh => hs (Or.inl (hh ▸ h)), fun hh => hs (Or.inr (Or.inl (hh ▸ h))),
      fun hh => hs (Or.inr (Or.inr (hh ▸ h)))⟩
  rcases (L2c hp).1 with ⟨h, a, ha, hh⟩|⟨h, a, ha, hh⟩
  · exact ⟨a, List.mem_append_right [0,1,3,36,7,35,37,44,60,120,616,632,5905] ha,
      hh, by simp [h, ha], by simp [hs, avoid a hh], fun ht => (hm ht).elim⟩
  · exact ⟨a, List.mem_append_left [656,920,1880,1884,2012,4060] ha,
      hh, by simp [h, dis a ha], by simp [hs, avoid a hh], fun ht => (hm ht).elim⟩

theorem L2d_respect {P : PairTable} (hp : Candidate 6 P) (g : Perm) (v : ℕ)
    (h : ∀ i j, Edge P (g i) (g j) →
      (v.testBit i.val = v.testBit j.val ↔ ¬ PM P)) :
    Respects ((Finset.univ.filter fun i : C => v.testBit i.val = true).image g) P := by
  intro i j hij
  obtain ⟨x, rfl⟩ := g.surjective i
  obtain ⟨y, rfl⟩ := g.surjective j
  have mem (z : C) :
      g z ∈ (Finset.univ.filter fun i : C => v.testBit i.val = true).image g ↔
        v.testBit z.val = true := by
    simp [Finset.mem_image, g.injective.eq_iff]
  rw [mem, mem, ← Bool.eq_iff_iff]
  by_cases hxy : x = y
  · subst y
    have hn : ¬ PM P := by
      intro hm
      rw [((L2c hp).2 hm).1] at hij
      exact lt_irrefl _ hij
    simp [hn]
  exact h x y ⟨g.injective.ne hxy, add_pos_of_pos_of_nonneg hij (hp.1.1 _ _)⟩

-- A stage exchanges selected pairs of bit positions at distance k.
-- No bit can be both the lower and the upper member of a selected pair.
theorem L2d_route (ls : List (ℕ × ℕ))
    (hd : ∀ v ∈ ls, v.2 &&& (v.2 <<< v.1) = 0) (n : ℕ) :
    let route := fun (x : ℕ) (v : ℕ × ℕ) =>
      let t := (x ^^^ (x >>> v.1)) &&& v.2
      x ^^^ t ^^^ (t <<< v.1)
    ∃ r : ℕ, ∀ x : ℕ, (ls.foldl route x).testBit r = x.testBit n := by
  intro route
  have stage (k m u : ℕ) (h : m &&& (m <<< k) = 0) :
      ∃ v, ∀ x : ℕ, (route x (k,m)).testBit v = x.testBit u := by
    have dis (j : ℕ) : ¬ (m.testBit j = true ∧ (m <<< k).testBit j = true) := by
      intro hh
      have bad : (m &&& (m <<< k)).testBit j = true := by
        rw [Nat.testBit_and, Bool.and_eq_true]
        exact hh
      rw [h, Nat.zero_testBit] at bad
      contradiction
    by_cases lo : m.testBit u = true
    · have hh : m.testBit (k+u) = false := by
        apply Bool.eq_false_iff.mpr
        intro h'
        exact dis _ ⟨h', by simp [Nat.testBit_shiftLeft, lo]⟩
      refine ⟨k+u, fun x => ?_⟩
      simp [route, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, hh, lo]
      cases x.testBit u <;> cases x.testBit (k+u) <;> decide
    by_cases up : (m <<< k).testBit u = true
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at up
      have hu := of_decide_eq_true up.1
      have hh := dis (u-k)
      have hv : (m <<< k).testBit (u-k) = false := Bool.eq_false_iff.mpr (fun h' => hh ⟨up.2, h'⟩)
      rw [Nat.testBit_shiftLeft] at hv
      refine ⟨u-k, fun x => ?_⟩
      simp only [route, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and,
        Nat.testBit_shiftRight, up.2, show k + (u-k) = u by omega]
      cases h1 : decide (u-k ≥ k) <;> cases h2 : m.testBit (u-k-k) <;>
        simp [h1, h2] at hv ⊢
    refine ⟨u, fun x => ?_⟩
    rw [Nat.testBit_shiftLeft] at up
    cases h1 : decide (u ≥ k) <;> cases h2 : m.testBit (u-k) <;>
      simp [route, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and, lo, h1, h2] at up ⊢
  induction ls generalizing n with
  | nil => exact ⟨n, fun _ => rfl⟩
  | cons v ls ih =>
    obtain ⟨s, hs⟩ := stage v.1 v.2 n (hd v (by simp))
    obtain ⟨r, hr⟩ := ih (fun w hw => hd w (List.mem_cons_of_mem _ hw)) s
    exact ⟨r, fun x => (hr (route x v)).trans (hs x)⟩

-- Each bit position is one labelled graph. Z gives its edge indicators.
-- M, S, E give matching, small and exact matching (656) indicators.
-- Start at the representative and route the columns for each swap (0,k).
-- The all-ones column proves that routing stays in range.
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
theorem L2d_rank :
  let Z := fun i j : C =>
    let u := bitIndex (min i j) (max i j)
    if i = j then (0 : ℕ) else
    if u = 0 then 6766683931678494346115039581161469342160464975127464136624581855891215929838371265969435324410509212061902565733326991454173217355771117939160652004255829587837777318697504290835051623025324513574479132557438293727574673497481862683017972772312807819597873713302923170690262152024522257831163124285243633805103987708310163660692998176185733856661857342506360253158335053828 else
    if u = 1 then 12831348963680246589375420941800096199122204470845564368545946817846130281552434153036058361621526200490790330141435821076589221600012458902086040115061794331444848024442806999263413753828554793809474120296238458397611838398123913153226195516616684718600049788339699113073629435726350309080459527945608746929931859216029256646302632520186793836110565776131291756610935324680 else
    if u = 2 then 22996440684119651313676153460305720915415111438456896896109856687095242164445098081008602760402738849177393099604732410997316165576352000749355226731385735864635783480716345082231077812232941891553016444148892220440391028957588323424480037206282578258898913054371715433121585507386264520039574529378163957374117099954978151782936236977621668921994585970349834186129707892768 else
    if u = 3 then 33684327378112200203659720788072559594642250645155111572311826740951908038251084210824488056400061218354759000751476269458708889029790121700067311593175579199724794978641370944518500734713283990487793152904792268736080137162023233772043245183792272603332059368104189188763668575701098392151357602720835066876365957789390069519749049562222144413532695952200195224576100139520 else
    if u = 4 then 37308601680383437294961833211570961291019375619497349599616075556561348262457088834135955413597507279073597337249449739190903572006260983449402017924924605566926549763903691624880962048011561404641316307475297466222496098868957968292155054955311108066155930252056624703159230607830770150553593210025798477124912129349873074302526107058430659873853445143820336843798112911360 else
    if u = 5 then 18192959059610735598160448745328008404745557330535438009355191136260633888046862674420136448897050245902795227838628993047475462502434595766775815586506979598080338151068280617639283736226488506934658486232259073406838126184981746949909306395284185515615036177129364147462202920298166644934818871420089631580181532865866357908835652187408883361130082511017766273004580372482 else
    if u = 6 then 27029172909898134554945262739339860752870345767253015399713498711115878538613995413428863128596988627332889118863968046050256231975812721622606299862538752075629850368630393457044272714126428522119815377245556665409496980153380027196614666906640763138781491306707237760537947712612253260899456231486728161201940339046717578031718903267121802556244906567679643378194030002192 else
    if u = 7 then 30542508923154460618477178222049249058793920026581030269274180385701498625524583354228063016520216191337486639437121272672388342369544962741417710009193119306695164124311441464072329241332327281600084283448366512534862204600709800594563786804959706730752120096020451591527146853339794758360038080967315555062459177105182879303847274401682380210699239153323302968001172799552 else
    if u = 8 then 31060178583850355919938120049230827677189725044062603130280523991904289106507370128614683184157880126586703225115942132538687682240465231569396400516940009095136161682348940801738914943269829297565601990005202921588542426510524491302801866304329568549461809796032246285052839928309873965411007160092893824283390541593734466252010769209343719197830106231941477622283638210688 else
    if u = 9 then 30412944834257068073989015709556986474220221478640152862290891018289314664397721134625783497781754067511383833073360742781622243938528346052149285120904023476657370072853356233034066085951663872803834726586184032635554235578068702191697911428811034472132718707396434282939677603248185950131999970694968476538064748824245997925139503949035285820467463415506444708897635696896 else
    if u = 10 then 26839674459769234239184215872206497906197664908763922445207648151565094442736800291593542625016247477956282556070485469942578022043641863707123566541394829128512277037255284098456743605354401023879101712497569189245732899597939687598255160447553978951734589050851828397883023215458859606793841827535263997140473420252466210375940020702869122095958408266082397525358258684928 else
    if u = 11 then 25282044317965169450289003849860318975214700923117301793541820078297135629518080007752081577400608480954919057920936882112419598342757645107945658006833651787383755873472897068496229430080298984339527865214704537185236699833036062618204276355116544838385481506683417632545402544314880381131905080042931334618973110841123411468409527671068322825706496733306550328760299685888 else
    if u = 12 then 17859886481363741452973385508354734631244422795154287106985010780696382506864403390672601197701658735126049639207341279565767787838936480841042328301575923129989194636911749595822699940335355263179624094421064262946721825499211948365229368063562855601389523583593577831636976434797278374820405327593940501503596023527446755626626794124985277394011201881175198925484845961216 else
    if u = 13 then 15271755334747697742774306027539302755728536043963701974133828644126171930880896427466857197600122467409650392329421969803787677194531763755134671984286529906769457992647222836111723695162836027538892764732473926251584555704690798542420304338160949514813498822614624654581063382279058275522067555259432520571784801620345550336712476390499630746683381082887644899250672771072 else
    if u = 14 then 4659026802862980950019879171580360357916908918763285054702219518880168592228507062743518140877621747366064522845826796302861385369796796183902075543521289609901269654144877367785755092056110579932514852214933742320231545946024296769871484682127284223134127913575230209785632615583999158927591762843764334888282950004407309542445303795086986288946790343665309914844597616640 else
    0
  let M : ℕ := 37863836749836624519685721051661259620651479953327743006663194502484140901918582305414891167792390423864786913161082367104801956308029685263277065823762123645244819709025429128413430784343673323490611018360672641799356146108642674174931683289089925743976985823695688250657636112607074957864437464351986304380362074117499822761840592495218793034615416125400882715419475968000
  let S : ℕ := 14648799354299942656060207982074679888004169586565288768809301522732109238738010477505112901969297414032117388965518356818053994277243032182277630820260282475892335208531366990309468845246497644049337964210537694083941136625837843775443963493167839313921
  let E : ℕ := 480466413924694555538017430095218397606645364456712074973290486986560836742860088621704667923597106164579237395752429479771014111450635947183862870171620649177776820454172079592947853790659429151345267686261553420310434022416368845990124225084335735789584384
  ∀ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905,656,920,1880,1884,2012,4060] : List ℕ),
  ∀ g : Perm, ∃ n : Fin 1241,
    (∀ i j, (Z i j).testBit n.val = marked a (g i) (g j)) ∧
    M.testBit n.val = decide (a ∈ ([656,920,1880,1884,2012,4060] : List ℕ)) ∧
    S.testBit n.val = decide (a ∈ ([0,36,5905] : List ℕ)) ∧
    E.testBit n.val = decide (a = 656) := by
  intro Z M S E
  let idx := fun a : ℕ =>
    if a = 0 then 0 else
    if a = 1 then 2 else
    if a = 3 then 19 else
    if a = 36 then 104 else
    if a = 7 then 128 else
    if a = 35 then 196 else
    if a = 37 then 237 else
    if a = 44 then 420 else
    if a = 60 then 599 else
    if a = 120 then 665 else
    if a = 616 then 769 else
    if a = 632 then 830 else
    if a = 5905 then 837 else
    if a = 656 then 852 else
    if a = 920 then 871 else
    if a = 1880 then 954 else
    if a = 1884 then 1103 else
    if a = 2012 then 1229 else
    if a = 4060 then 1240 else
    0
  have start : ∀ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905,656,920,1880,1884,2012,4060] : List ℕ),
      idx a < 1241 ∧ (∀ i j, (Z i j).testBit (idx a) = marked a i j) ∧
      M.testBit (idx a) = decide (a ∈ ([656,920,1880,1884,2012,4060] : List ℕ)) ∧
      S.testBit (idx a) = decide (a ∈ ([0,36,5905] : List ℕ)) ∧
      E.testBit (idx a) = decide (a = 656) := by
    unfold Z M S E idx
    decide +kernel
  let net : C → List (ℕ × ℕ) := fun k =>
    if k = 1 then [(1,4734154377817483924257052146248040629589044656093060062172398373588989002257205165302485153376889271143779210316053227365271578212176333681703388487920479731216711079809556794434509554059837801493400743990497687741132636206417355826644293148694827584908524993894821612516411090438760531563158238227705685396689915675226386401360049132800813621320112108137133056621440680192),
     (2,616268423454612313728094058113405163837177453200537736287914235649220100968742228341450147139193174619680866002984395960789070944871220232413804353359410178221473785325826247631813403218824770575355220269940766525338057153151186306873984989976930888967027891970879235132715512769693421098640218564031132302890836921222048206017916627198220818874886372542942352042361088),
     (4,577804975310248417430420684380062281541925619524668892829887341651327882906833057065903243918133738477476422696285206022066844892145928085950051200192300368690974212678292355559916542712259679338839629883546941188679842490761444425400594814987762393827203486108924001129312333880465895252159142455283643277707826618012425093429076917273600825584340709427884054533899264),
     (8,180549256414109267756704560916786891830685867912793060248149927969125421110297846858876099962126224406698065107965187104692831714821565624634874584218688839671678229019280108880037379443899295841969035860025211026549734937849215709825985664352450295945731197635491556768816642262122489806071502618459718945366387534397273217768694701696561829111604041658949480136835072),
     (16,2356162404403130762851998878163138690676609983850273164353870204786334364760444618710326945741439207354397393819314151627910888121081421810741947543505026616854759432913460907463757642183093393890823306933456230968021328717135537066573110609169656185642565721124903907867840224865816722452312602895833470809166820555720882756190290779730393326661586118024775698575523840),
     (32,2995088649156998619265592140561252282163139603384515623701466183949622188588708149972642147550925164516064467764480743320170081135504953174942701244821173477859231260181318576422396079686353459087550276872734638492774300690511838596807437896306880257181875518058623534321183104288667983442124031167214482143295553756849278729794005219852989143710895254621931567767879680000),
     (64,564232626548945382751679516889910913527837363712958791051200705963211378094887526521386745966858618852403799146378393581097060028230019738536967946755488664691383115204909019016981092805207620864081891305676205834940334901167436353854195555623688957178213443672712420345334166102012668833130557771891554037494660852787102706200188332580606694315352479024987888418816),
     (128,18636795125072074328624880003480219257213162165209348834835429295308459836537133238759887828296838016419626709296647903852203272891871012135359538203114146424409841905159034544733812438222913855838156473915358598927238214849592188289554108181835608205930935345809098574559381691709570007957366840333861804812096151445402791483355095067708746629120),
     (256,6341762831202511818046286869012088109416537594682024413959420734738443002689140315613861886921562433296406564512276018782371227179235043823904682258519818240117162795180113816362100165087081414158817625375768604598550569705045986395978891478806760445198303721779186934284492908195754672304110171964815181943972612353393306658899096303634462393659068963997630615767131187816176971415552),
     (512,734325967672496252838361563461389498422600117641643016821674676995430751784507356744554794109989802868224743644948536141057359918022229236662621988001089819704818866796260303244238830789599004746541674265243889417504623734688502670171807240542990059300373617072579421544220180512020514999737787515922508125545461950954331017064499728279343082339045648060161238587961293351236792357544847668848664960729774439395221457965013476091514681105020943200117877895069696),
     (1024,54768532746697850814909235603658475431611842961032641739284691638465596651501769167243223220582851002307641767868498152398869739998166635934480940234233263979510901319591379663663951602813587884349307379704032603808725955473358263460769961961356538363667077364859668971904244570845991430027795213722610302976),
     (512,734325967672496252838361563461389498422600117641643016821674676995430751784507356744554794109989802868224743644948536141057359918022229236662621988001089819704818866796260303244238830789599004746541674265243889417504623734688502670171807240542990059300373617072579421544220180512020514999737787515922508125547242681888315526144875005122376986890024186202625547560755081105299434104633028936762454896967291031411312958155357203059592799108174411214245934923776000),
     (256,6341762831202511818046286869012088109416537594682024413959420734738443002689140315613861886921562433296406564512276018782371227179235043823904682258519818337149543564338455312538049355709587179404634005679442265988920361624450309444803413728705556364094735755553722302006371268307678863378715873849906205110308160740457524725495590166210876497157525405032341390912850153160899462955008),
     (128,49223907099650518843328464141267173010271016960336366578139253708687337838459158460685217648634654056827843377003745136520077361545533789079922370102503667593434960085325248817014169104734524276331961781321874046430804872083067572839897658417898236976684950839884344003652002005036004964627119093534195140966233674285676180266858915664146414436352),
     (64,564929974975139416586617770588289531636849513084742619639082166095813474798843650622103570252855756765432286850702227215107348429629338422977485674951874163149186519213977414033682069754268256792478458327976355519823153362361334453071423726517566958725192739222637512012056380705722077147395124349967126628429628925882545971900819177222686696730547008626681143361536),
     (32,2995088649156998824334866604542510983646129872545937476849360116932488915051602797119761441532931053540155421564030065947936674924623678075482870660064068252853608173245105918115312227221268301223932524563963259687032181570713119066622794745028457348631777254232987188843905334722957116690585870609207697412240807017053791350934124406644990952893279781498183085604173840384),
     (16,2500601482378999455976979810738207276117469016905103865220422423827734413127671095995137390627099949561817285721001642060121268431374037050525545666808533570808680795583636669958497969004883038523127393168644531728954562720671999796496560441743019649126006355316151940620550613664831409610724427395738169878603243141491218040851015837971471642326567621502586684660776960),
     (8,185064905966626963657514024751927486075279085606426372349542652284615100562243832286345934553322792977158043536926076973740775106502407819189080050527485188546049373827164850433892063591836005348142630775768013849286908478358483375777035229479587347260540579138988028272963397467734530234259900995339949163550228465815240033248795942901155539230521092544564980409827520),
     (4,74531739626478477204537102745566289857434480620795358076348489306694819550400759288521492305098790248024323666058391451383224645900533551469420619161308421059222199857912499268515982415653662392835538273594462912917731016264984311619519912344876510398382074373089113173886098979085858687219580591944926023455348886027596616172996473142888966195814689197040055470146978816),
     (2,148521951254395780199785034690553616957785819400797273620763242662892252067406868874037392521448496022980529724711233849393306070265400215381205058986674328140272813408622398253144102646019701856488335797423553360042825765750326279200025333667831331301843619627817663529251935964248251822376324006419912698486208310731453904053074411614295064776524844167737746644276347138),
     (1,4734154377817483924257052146243666459097452492739579190932167493522912523898313103290023321437080929953575492386175827942029525283710363224089993045216201920779084618191291678545654606351995269311293035310304425794073684746060443969300669304009401621914581479961859431935596587265634848714955724001951321275635798474723160884633933362768691097779564703088640254709814280464)] else
    if k = 2 then [(1,1189333913971506933300556399150614368912950044281647661567070421536972324832240784166399023029580514830326127825571806560499689202439474423196755512236539681549598541730332427470284276379471402479389436753316688963422674435908118789699331408665824914972558739978257851108286725056471669011634654080721556969729975978295678083704188038172883080557075791251539762507555029252),
     (2,578889411767707816897012745087972589534227575474301218358547727866731041651972409572661190906509596154204528306385408094054797829591472834753603868063172371749209054219337756098310601746859675069534912351335305011331985173119400617624728664287249127762044756365385411395522996127435093747447599566236123492426419349476661512548862390934343993161234097731853258219061248),
     (4,593944758780018491661334886374236762314351872667295199040124503977282200217067396992694911014829190631374981338073768691158054554809987001027047000850837924276339163155493295293294818709720054681092139453773323111249825820386884737448940007059487903923029565679196158028571480029820623568719939535250713197808013411681709693259530187026994807143008218948019060520245002752),
     (8,154599079377625960275626462025577632548077285229706614245546856689581317301512851084085096244287638954928625868649988494111654368238245718446098859879348429296239372358770934454801048165672359931189944588043568292693635165366007997931507415285013674287366171231616861061819905609039909708011568990466018348763000895724626636346374791300547767693164235904506755385655296),
     (16,559701414286310973054863884961385607391704026641558771276087112771335466663953742583456259937442557655711465590331011964502755999293519267892414143882260247327120408198192642654715089890707101421426151937074529591995640201532840211174608575901994579097097180098201191011335208858948507573045882694082235049299322563880219268957276918581768644477289022467822847411617792),
     (32,36682902876596480773985637632152301395401393734132512339281627847233856863427575033363994243392919915723853838222539822939444949449579582254823636138871301629350796051737022533404849032444966316042070234968695301940726021475621075557119783433807327430203886848225464653817597413142126041613584261896392806739714928423165055350723228178991070441473821151478122341580348063744),
     (64,2152309932048218827258422212006579849970375249362489626167444207152237604076040785111759001409428758203027914801926236977375925132631687669506780369314749172952428794379477113222858039147112356316175076394802399772623902066156632305970475558592091286855023197954597678658972012296923638000981792397454369676519329052744753276995947058824609831293828305524883456),
     (128,7646597565948402328399385040547503038442591453735097445576324394205090773787266141818411565499307550650933169535160147174602824559326911112790028866346274242843653925513599148262119965230882143013240980396492138211621067821435969131500756192911597177950501258778384754630212331886938987712112520548678007062973825694315306027324897859761805983744),
     (256,2602002279860240359502250149316138087772608914131479830430514443155942928657486037174454708023400146750330254162872585857444907381834877846244353835770065136095598209317123078047155339917021392698849038545176406409985493833004012228898939859185975847117914706620277794155738545458633123156437701516154581382022952270294539107687684172909321060256188858842583198996457126440790619324416),
     (512,301291280185277140808766587567637277422089878371622123760298885370877108057368023684507506829948725795253126384532467625861619447874449529875645818855442304742330802844131635378166540066134977428073008600922983851924902664926254375560823248891116627553006524911313374895909966341957016229076584013890900228277899336142422337886692611949738236199197054423903736930386970621709528346456088196806954286256892586989663378807796912100241033120020434018001535954321408),
     (1024,22471330269613062718051062072266032181172227037491260060576947145174755715475844934396963696746287901240824404638072945021264176871346900675599145741159559838976187460872683999943073461358147317763643933190784487291588510936137674128068863265336684857626012695449683405409084040292769976771543935355189198848),
     (512,301291280185277140808766587567637277422089878371622123760298885370877108057368023684507506829948725795253126384532467625861619447874449529875645818855442304742330802844131635378166540066134977428073008600922983851924902664926254375560823248891116627553006524911313374895909966341957016229076584013890900228284603649318687465416222371568423109281753887278371985384808056486038746706586332746259109702773141518181201635095363003428775838891036149967637980070805504),
     (256,2602002279860240359502250149316138087772608914131479830430514443155942928657486037174454708023400146750330254162872585857444907381834877846244353835770065524604154021872459632662386284196330926384194222791365717391342642199618732089190156101924710095196225433159500282999416155520485642393693183321800982331569115844671320782606908711831899093217194580769030736886385105023961076334592),
     (128,7646714242903611768763216459373671058879747218742523747802762979275871788536519703448958547582455800627608435343236927980777863870433552217559150879462293987666355625059407608158054611268518731547683423582575970665084711099945296647441820652872899910104018537127795055028670673139834812828911530895336032843687425924442640935210317124633437929472),
     (64,8543056197782392580095492365007115424564474921640208008386851321267719381476796066049759119468631760562097078280853899779675159719817464648666691530969922483857706316678810314617900526180821987572981772853449335209851403429823778812543131077815217305450841782974053510135321923979914381247019089802857174121133348339563797162062872966494085248434660790639469264896),
     (32,36682902876596480782196048444714171318434335475177368476282835353555637740269476075428633112984344902083851024457866628106334227723388787050651204483006992198691785095186891537108206877589872832544642632925744037730620352547361359713705613389983705178430413947337076813189257152609522360079346250223420540073435094450359055695290573206333799962252036301471384273983719211008),
     (16,568728872854903777342577752125274556915936212359769766403030147149996860886550595998926265716701105445725921189542367337009201748263192729445604652935551163026075981521024675996462436501255641944164891140656916350208756293384321454685577081043008840129347568734385656632511801826531473687921318011370636726198785845256161686283368343435518664635131621288167585534181376),
     (8,154599113815374054700445196394116338034413501501661752535882608706115790273263256135363218116163242390957433372497932914822458453432164534573720938189217175970788636395028106196942029076111122633419636971932978690724453353984411708476238914141612388763156299686514940821243334705027420093189134974524165000836617314870125639179284500172876935792198046053957138552717344),
     (4,669923101622349990531704021173045708601024012063997811079820844090724821307900351074055148471811188274329298663727003716553702669820160621282192757488050198603730543341005429082651669716617509816796909639163417033103924450969360835153933253850907975608906807343922178797537816264599663676282516703791801045952880128302230348423202161273585927772527367365356620812843485696),
     (2,631996457275900575547382901528988745890055308518388877076757911275019087227368165578583797994646716088242539034519918367794040740025146993923052652863606739865661839271907931014151281285549947225692290787336809552968435987828293218958350895746049725945045474858483658019252001805046181724142956433469045530478891912805284221463373977358378278916822355123561822177722626),
     (1,1485200519821433410187735849818980307456819459891508329131755110759764216287453283581805027399041790138531617670954861613214445584983678058402650425152429048934086721690611396748864871558790851067633705812177736901240151479346269895384935595153961250040972527262791935866842977712127954119446071615035080391352445761689307284081132168442598057805243383558929162540950765828)] else
    if k = 3 then [(1,24632505528472426294633491883859664474174922925495079848215096685462083440833223330940860708640160396101341566864950933385039704663693963451365727195354369971062220730871246129330502414280521515651445235327712241750361963447513334795205009745788338526595069460284965449872270166603319834849979549347539246783880874810070667117006718552604490650006282721176332669739352320),
     (2,20124752758120560042228177588677280075864871515144294242221940758348823338359136461563279196331438017065008847847695800555836230929500009197438222600492144645890165189371822115932196263336197856510444326100769792958273727752795161566420144605587542463331085088554710271329584898652722180145025055511203182741274039969620515229700578090902658092736780715241373523720036942352),
     (4,1164575491400858395317456523666149476590735380831117470469936193266902693378810636482140414104340525235312050909401296103681161080951851853480237841406543979521647668518015633757595647761293786661737795666635517533427316233043770353588786171229546494108004826533581470204985903163943380269614597829962281843457096579050188051977859902377778860092550501962051600636706816),
     (8,75606016141881025588182589248662233499370730705463437723718970770406957464772753415378962517694550905005478235537565147383234403086457257925062939764904008974537609297107862432782379205760680682453567555155159320624408953284867148090785790104764776123968779420311459345584061286244586668463675769889315121360172500574033638955694576983595242367025852549929190083788800),
     (16,16828280611345576688519209645682575879104966951909416943735823935739053623191029264589177670783390947854225987658901861630436647693812529183788843145118884188866939631879746852905471552918260850435627560010321240153509770553548965070734526635095457302919558671115225492681952681453702511969860875254601776069566149730841480286654591073941163638708218748617137456085467136),
     (32,1102858198145143713858796927798885457289898630012326864208534854860194165221669459474017009397883864283841225670080685229308211016941602362931365784512009780466145863804497516857997466149173441458558632579744106791516704186251469607236734787689007031547993163892602327218189243380376905281208003412127986576491699370749161722059229621199632688232833293525719864203293772218368),
     (64,3316038539507526450828162701389363831741558182884461394099460603298611856131844321905209072735238204802723755743019047488953864420676736895353595654061820335316650891576447702374262005709491601895302248220685300547098743511661135922462877610464590540762855323062338133094478406316995814067389538852611071390296643676229968330752),
     (128,60214296659777204939630489571771836344881484135754241117469667079674267721454486108277563868781958922745005934959788928959078788759633209602764457661606744007611649189652171175740514934845053327068720172751881420225897212308378511334493314159209601352259248043894108534532114076931780775630707720405236286781857223563867018276543643249143634198528),
     (256,19187601366000014794838168367078059716495247830432399509259137748853785799840762557645177388182115388147915388197165679681298790371374803519710707619303238836529649557869117997484039951020102796610855067932885699126452060409750924682953324014971996969696026422324940086188251692084660580274252474973800495231757257804237711219493457802243421284579524978097525444182133448080385210580992),
     (512,2221772449621923842608455023763059007541322209472446239807985444468223694494987524422791870541712338292582175608091981772649375432322318102398235315550554920175757083807770893724025626728289638724514870823275462306992662538578145567359491858037032508688578363296947234330061790565263303608323384006845819129516127560611615641398911006494427767121951580297507780991045144508355969567435506901520375281589978837074295376163559560093319643992309500732870082426830848),
     (1024,165707359564736539723790690643273776413228492731950583776386432919573551485275165695155177047054853126334813100296626645743976201695657885843128568199211085677229011420568966735036561645158815135373905332717772507537194824527170742049714842558359388029317013720628151889012327058017510044007297336022545727488),
     (512,2221772449621923842608455023763059007541322209472446239807985444468223694494987524422791870541712338292582175608091981772649375432322318102398235315550554920175757083807770893724025626728289638724514870823275462306992662538578145567359491858037032508688578363296947234330061790565263303608323384006845819129516966370151663291845145384876900448818817235058252971243854740638167877004684175723798067335653295312326809804895891066095731781047365303880825995043799040),
     (256,19187601366000014794838168367078059716495247830432399509259137748853785799840762557645177388182115388147915388197165679681298790371374803519710707619303238860787756317228869978045711961796522892655427372526893192235681375717431649674688589952583405260280482014551463040281738266212465438347264733831738337571845458240003145299560960904266312499566542889538812160308946023469585050632192),
     (128,60214296659777204940459554501600244051480599137833266271808032311689414356009148685695112142922085938973925446196024679585613005139152415059043144910731935911658171820662704474220502106566209843816728998631539016768882810813123428288639343747642391625702489492851914516195285672073227096003768151022193264541082848076046646392525015302675829358592),
     (64,256779184133080698967238803581232952969943561618142495128355521761464064432730387591206959937880387422337866875611946456192968494523362514806708282233430542528886249625608155902070456519866982136145930376196361255812721242147304608000960894979114975702131491244358759919886691901306482482486077007989843268403047184678854860482025442931411650938211151748059426193408),
     (32,1102858198145143713862902133205166392256347245837651098222061926917597691334993579902232928295208904977917776820518533924985546798298181909515334162998924061920405968330283817453189790653796421320458706733288026265866907544238910254513314666217987400624242013680690201913857208710469798539732916189632741592715158514852689070822156572699311616704555515650200906935434327490560),
     (16,17983793220502000534254724690179317333140867993059380445334993139444992904502068208888127340105270844239694117310477545188612789289554999083352133854120894349541385907486206033944869693911457063655960383024289261616473218518648244151233442816951025820759732579895289100006404471319402782516909354260411319243633649249925679160185180901298164367863682914644465726596841472),
     (8,145570896881217323026030643294272784883650798412152693243548524585416586676932803183354195599011552989427879441934075747515325930586369995314188825810640463357848813906189515804061905305104714474098385018610193012754582487634181464501778711918568371523672012839036995133276934094742361328720635715549592715802463280057305393376662859973363411561038496470336906184359944),
     (4,445465948047503519310139785414019428735888902201669331206400178478940536372310952163026187631954492107853498865301522534545628896512168358908245291059715833681017646231731415913820705783815853782755348957378101969527329196370796756692962982348149597182923848759512557533730184531384193759476470074051231719743233150552174875802697187554820402432163028130008373954254995716),
     (2,20124698593467616695594712112885315339146560940580736807097118433513500271076547079651889467281545707471123088926705311275002111464278515183388866715481335300095322659698801311912459979809558746411836525772241532014230873353024481225239605290676995314553137752531849839712524061904516431004902999200076676842165132570989766444327853698535328956586089331283837720658597388816),
     (1,24285018430399701604050950127915736427434017950684168310016574137822140146024181065651744247858861759590281990017391246871142330372777269619240364402976532384755141073483244002774159790169790647888133365572596882704095642024822050187097535300693539754167308118731918995160638464940204708999294990889012965412106927114053717588186840664014459730701441346142668209994612992)] else
    if k = 4 then [(1,19932609914953205206580084607963149231160794226961569283221576817907922786747757872698824580509989385614044448136171679832565188444532805600282936839777225145323817832919715209378580488502194230790324986288507588242821392348579592593851752168769218835181146954748157390059365132163821118293564463680278348835606302652503174070567835985734733752063287466272072277935789056),
     (2,2367375685429001872476548215293574682893696963317691279916586972369646149355063927814094642864282944591376274627707544659132055772200021218194881694540677256330309153631149080320034110692828043211896562778889482961393414301336623065259956463232212277138964214308479010331482588177809250508592771298333155600991481325626996335917552499816765059781103124956120930374289195008),
     (4,3466542230744908542023492508261974087628489794216298961338190290915110802393884355145675900645946568829373101195520249098143222138417832394360187903337685722868741026429090105114300319334976506106684526447523364607266951594658355481594378448339427634084250876032085772206542994420745768839597373583089450373624474674036302161508466984930326313156495516992614783193710592),
     (8,13541731445666571706828428595950613240986119622814832754230254505154598944321106586642360300712707986543423593021330114870083896770709350286386446937463983279219639653142711345024154480741919358171764332696797279961780956567687160585738880303561136790187185995344315202216673282810816134358036476701126771497729196134148552042751326621229624346302891916533296793649152),
     (16,10688491514159813745429075062841154172652608304406937984254935806263017497653291370288292349275167103721954976079142752102452492251625512473494853451210428618430615582033272847008161862216733181268016303631724280571325665203916760886918143717731394240222242301659076681904410273528308933241967274846357782152090941552616944977189707332066125381427210059410664542368169984),
     (32,681612320169545758061997334342960939805723199663805210435730048260753987583012750269152596242197801465757057698522679973216126115945467442979295766019073200455757922491611002016679436930975485885132570137596625231218263256727010643408627233895702480548134688769778231685920627053591441317638123933550221664350455770609123815948738202445363632376514231949123209245344349028352),
     (64,5372434629133860220190429143944923096208006167278731296135635475805408528133459262033719876925490945897219958255099444129557827334355803213898339929472959031965658201119362262465708029421336895909044900426364199815937863699318452891403775013572515169853611777266409617259702196959102760326979994008491632832098084513854802947195917569011524588150639724533139898368),
     (128,53525786684648738488565517139923512350737804175522133355347910408747022699318500338145882775287186258988630879957092345054867639968287531266895722860858345174593264048849592800133315322402500607342328315563468443488959849721476549025802314862906986263584415911819765932086596354649091705623338729442927789747985951704621355811468354172549553192960),
     (256,18213881384357376451220799380096341562823725407824371535245337325498597077775354942201622148876706246491369291615226058884544374337586541447933562600383822125719150448430590997247857201463156107735925098171161230910091571913133896977263837910450575175632071648743714055230442180765866795153833190795470751357291184055215730410840223752090716987557015093789579575634355165381181520740352),
     (512,2109023378615401575878159738861241683136791293663448759676086097246023253362070157056946243539984940116146059803993464108939958390061732411321648352762913867161005919208369517737848478710010845941768652709592813782993393489663978229152593929202761329293445732531064509589374841720216989290887561658191942635553390839592303950578139591835221783620538721666154417754000587415796118180232773460279842071076408186080154126237149274303003328453904897458044502932455424),
     (1024,157298149677807246594507639254942889978812700932036143626310441970604468540946935654373383600726796855691151531697468316451008632968454104260584313339412396661038089802259568977131732001394616029322165764322551849825837803634165920266577602484553284759323663918010608770957873536677278072552905327403539103744),
     (512,2109023378615401575878159738861241683136791293663448759676086097246023253362070157056946243539984940116146059803993464108939958390061732411321648352762913867161005919208369517737848478710010845941768652709592813782993393489663978229152593929202761329293445732531064509589374841720216989290887561658191942635554333628432857826403467817794954008861066141079540420357080404901262333740673841691989778641698040787254148313195850831560163573944047389004869887552651264),
     (256,18213881384357376451220799380096341562823725407824371535245337325498597077775354942201622148876706246491369291615226058884544374337586541447933562600383822125719150448430590997247857201463156107735925098171161230910091571913133896977263837910450575175632071648743714055230442180765866795153833190795470751357398510644302210099700907937066347547743063751785355354967744096702404094853120),
     (128,53817026949470902818390323195686679527284804856015000906034796122739426751962453459011670656840142278831211762047727478774102282312647595372587877778527338827613131103972063957961339465411079534467707360583934942441268707365375693304413681102853877477147993105487190941299695687658198090877190213335683717179305346866210985458521364308440794529792),
     (64,164072669857642964255569478998183136786471898374589371387663229520897777681114052224916033093582374601053610403702988946752364474582165981422271424093993181523142851573078376670107898081011376644815964762319957690422045257151760515830552103981476682945160342816789910893176963974792545826029265965740566550252335223178095479926421673634800917271046821179115639406592),
     (32,681612320169545758127680620843455899133720792649270789494799481719294979519425856315572446745236441708939087266024151249531149652871520269444790261859622239634411611101288272821453354527139076075414440478638369442075524156559785210004090173266400039856985067472340306910046001000338285942975217793587333634413858924364299431453590217388492570071502671821032323347353859260416),
     (16,10688491516314225543021519542879094657754650799828899455068960469505318543523569680450862107526009070168735263509688698267273461602321600171301129854141752526495327285526961649035785339537481344326844399293528435900227387769724744178575630970683556822692527409170575234308705443754867920324221260000032490223963424060799830592116968128965108536243614138034717213820190720),
     (8,73966348193439736692109620717977442913048673080269386098362691713204619564417820371598034417765552580629864936775641185317529354147782159633796686535775309454511781235099019245792408306754071410026488422077671881074280187120248013263281903794206849692881037734899561544496647147412919574813789790291092529221761769040862868930566775152723752029528620140450753196820267048),
     (4,444881416656785417227304205792610995569664606248396926728698238537873216067959223463679807367208587891632432648442618260383261115199459846955781752647581966869063244728041234996838549564994351198301660933207010208580414178132209512192956486931100942051146763670475025114807686057710122370407455301248010531488101720216402356835915848769323297462454491609053543284391018500),
     (2,2376619786510089894781901247562951778981245776874083424445395352139253354166622208100373554784042986559369562605350105640421811196057789448498480629225095348682515096002417042023750531184091197661536971776055575725046665960966708237418049077990701051993140059287337712751073019771079541031670988834234891742899287495458906439039869928261101696220631964483381098365646340096),
     (1,19932615700362302552192292278602055104846528944163850018506210065454175891188976247159064418804213208883177955030895874100561306168349687879253833246117806565239621702626568036332320846514247768259478861427951073081640319910842412706003622904156438665099599193458872518209806877409575019635027700059817167519997024062729084967255619961104021415698222855680460159054795776)] else
    if k = 5 then [(1,18936635231150367268785974729542930849656268368595669585770377422267298869765700822668872165231268971871620237014999264357475159268296294922446329221088693202728981260787292116849057321835273301565393662115942577179373847717743959256858393147663085553888452048961540499781722503136198838173073575761820281598929128149039705631482405724453226258351806747413814313958781222976),
     (2,37864145028132560182628349051661381110624945286936862369328766640511912543276703994741114688723604382231171266685270785926774956815271950839875539956893200107441340203820080204350863554221604891640785952312778886072267668738825596932467517228919787557589655231485238034708794578945196450662033709856810422795563811767138701806270624785220075832184643070919895481745064075296),
     (4,3473308439271553942450985439035102513024467165102452111248415968687467157937710317057694972843194748884585452803705354517968406422617632597476040419341012281279172155102562268995532272960536022116825472976943619375773776738020442495744020992317152734477807454246219144824289735192231840644919709746681803054243736308368281549339851328105693870369111456676454186103078912),
     (8,169266434506017199621266322757917539776068559120282107148667140185432257960319829367685526233135556712410811417436776461280589964508015946222582841034450262754641013018927525169294467571000062718050637216640118752533971745337662955246052176021511160004029917204908961439579885371203955793388964078672019809230242138606627460422736603396442019736384335335876644908826624),
     (16,9684188574607050900577807665422453167364583150005504017442881948520166151216542248728958275754515721924631669916956434658439324877431052589205171152565990511445811917637377363349721157387660634510987401098695817767209439571262395282607726848190115557588752727668258241972064261146489034860666123018875616212242395621911023744788567424428787871891847841138221943493754880),
     (32,605822561564866432192227849586259502209995758637546599852723122836205920154446920744797775743430565848679374079753792792074690906423392998544015651375587323623895266027179752143198110138649057033794621998230568599778111726589704082803606129652271047240602319326488627863865535228565931899557125680170535913149623682315469975369237591492687319572455969489715092480754005835776),
     (64,44079332926304327024544185812326551178711939605326903583785993469170223762350821418913751451008792090149674000871461077518312550384225742369663173311459514035033428869015377244226581239485055262933722708754042960306276790015627792815582922309265703497386420521329007434673459908545932464346496864354867023784615590410990044323055928875550233815170430085828911824896),
     (128,39426715067713193964279831899832862170965031308766711597162299962909043324406476304330903553756859181497330946746777217542559724275587696942018204734541908844212725135714098397533053888909844431672685759556435621283066138675242108276376990631837481141884658914614063535418669198193663999989662821598293112320913474490291704438170684211238159777792),
     (256,13395848227480686539791130408464121869755883659095067169581862120922606642689704156516428124626621265569524830714027528195862477997992801448685896984545826803986070439949313661719575307097908883150297284688862489710281827984913973188357305512656336960283474346415894606696857421896849549819813352356471102908007823031857697995132367940410655470064265902748775354208842718638723651600384),
     (512,1551133253365987637413900208019311477287433947050484877990274711334538130478990174085908289656128032780849979306806688446701492099736588096550561591582651440712324219970984371808848557447257480009570644282452326250173142051309081290731585586765267290581309520016897041793089015006807978455029263551967135386101470412151140070695999015039423798290329474880141222882904591815089431493331445164873635175008649877363023500240271466591543093480026461798078457944473600),
     (1024,115688803230986357832332755752953870016724274316808655032235705340356783682180709700528103431806588038777485133528935492183026569769725986408615628082802058602221236068618223861332668511671053599880801345079583609786872496535579303418691761424752436035418119784066880456490339912800185128611549877687130521600),
     (512,1551133253365987637413900208019311477287433947050484877990274711334538130478990174085908289656128032780849979306806688446701492099736588096550561591582651440712324219970984371808848557447257480009570644282452326250173142051309081290731585586765267290581309520016897041793089015006807978455029263551967135386102321519282557193262648949453229767899099118629083863697031481182822943324544275095147567141476312733152083447233542562804177593218530335634995806275108864),
     (256,13395848227480686539791130408464121869755883659095067169581862120922606642689704156516428124626621265569524830714027528195862477997992801448685896984545826803986070439949313661719575307097908883150297284688862489710281827984913973188357305512656336960283474346415894606696857421896849549819813352356471102908112094061796495490273537929256562139479182135970674664291463585865662480777216),
     (128,41816260493733742908120860102946755928535169202560942788050617546018694385717696788279200030354936144190950062635458795476313223507081502181906378489756669685747797155393105728334446847679278659002777318524209263615509681386251534801155090346108824293665297424359789479755874581255282357764710398061704907233861223919514261247135922872714906304512),
     (64,185133389877055035244457168817975244353512898107083004056809185610125452378613375049022816728116712234070258278764041153600168559149971654949500223362031202424985860720294025053229567191726866061082297045360152426983505260192256274334930114571844162598767547817871376511334385801138752920105391075207544879939719732614004578842423458831085600437861631694310399803392),
     (32,605822561564866432192548576955717084287974345206008064570975103153397939536633959401633370248303750003498361241765107838053695806551421496500603804308440231736412487006022548872237879393709577385417563927289370724775689130782569928185902038703287341048740067330279681001745449985140070580415558993020196252860707515691022480188317766141143812388159955492305148067047580631040),
     (16,9684188574607050900577807665422510138425455127242111161442563666064430850969988303047411142116465736552529307585138145095643191442433930629385737840200068374069456804473158800113383353114276836843689475758355519681894774439903593303424900325996889933346168437909873370964958680012430114123699497012017288006948370448987900332934533373506391387949332492502621851840675840),
     (8,591791715650703275351782574991534846490207093905469413475995700774507947971759892933014235573373777898180349149706378382538200830966744272913936287636107285862505740918632360644622621115537076036253614520932073393681258423582860037077135169385643015621142228285265467185636962656448741767833912340768770357120722029934860890197275697313905392621618367921317677076473446536),
     (4,3762226260220805241700989633870538818717083555039687711156745424696574772037002341238171903413727749070700342546115336876710661714055592479240225961168536451096383816846834214009260476276053621879369873237747287824759805947528435610235572170884758405134622305837309994057322066779964134711425568060284787576392234454777350161101622907406085220089620898817722568943862276),
     (2,41413918090059988111997226856272246320273220738052594662450589204481735608577258303012360576682408406747669250505149923126173513436888083772220067827267008258804257362130686011492384824105629961936374318531204767834443009572250985646090898106008288295408783291998634622117454861368372987085504321890803588263834044726467809590277292914032221882066528823167145594292025696288),
     (1,24852859723312339849986868659158142880010760581967567367787822105193786594085830533904063570067834424458061399918637401850734998003460149791560583845594424346670245636233639687970733874044483608656541834657251305156317316047172665811018081407882503654718605616376915798631714941203564823452991964888306770753922090009327114233959760078080644374898785103077016411295046500416)] else
    []
  let tr := fun (k : C) (x : ℕ) =>
    (net k : List (ℕ × ℕ)).foldl (fun u v =>
      let t := (u ^^^ (u >>> v.1)) &&& v.2
      u ^^^ t ^^^ (t <<< v.1)) x
  have step : ∀ k : C, k ≠ 0 →
      (∀ v ∈ net k, v.2 &&& (v.2 <<< v.1) = 0) ∧
      tr k (2^1241 - 1) = 2^1241 - 1 ∧ tr k M = M ∧ tr k S = S ∧ tr k E = E ∧
      ∀ i j : C, tr k (Z (Equiv.swap 0 k i) (Equiv.swap 0 k j)) = Z i j := by
    unfold Z M S E tr net
    decide +kernel
  intro a ha
  let ok := fun g : Perm => ∃ n : Fin 1241,
    (∀ i j, (Z i j).testBit n.val = marked a (g i) (g j)) ∧
    M.testBit n.val = decide (a ∈ ([656,920,1880,1884,2012,4060] : List ℕ)) ∧
    S.testBit n.val = decide (a ∈ ([0,36,5905] : List ℕ)) ∧
    E.testBit n.val = decide (a = 656)
  have shift (f : Perm) (k : C) (hk : k ≠ 0) (hf : ok f) : ok (f * Equiv.swap 0 k) := by
    obtain ⟨n, hn, hm, hs, he⟩ := hf
    obtain ⟨valid, span, cm, cs, ce, hh⟩ := step k hk
    obtain ⟨r, hr⟩ := L2d_route _ valid n.val
    have move (x : ℕ) : (tr k x).testBit r = x.testBit n.val := hr x
    have hlt : r < 1241 := by
      have sz := move (2^1241 - 1)
      have hz := (congrArg (fun x : ℕ => x.testBit r) span.symm).trans sz
      have bound (w i j : ℕ) (hi : i < w)
          (h : (2^w - 1 : ℕ).testBit j = (2^w - 1 : ℕ).testBit i) : j < w := by
        rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one] at h
        exact of_decide_eq_true (h.trans (decide_eq_true hi))
      exact bound 1241 n.val r n.isLt hz
    refine ⟨⟨r, hlt⟩, ?_, ?_, ?_, ?_⟩
    · intro i j
      rw [← hh i j, Fin.val_mk, move]
      exact hn _ _
    · rw [← cm, Fin.val_mk, move]
      exact hm
    · rw [← cs, Fin.val_mk, move]
      exact hs
    · rw [← ce, Fin.val_mk, move]
      exact he
  intro g
  change ok g
  induction g using Equiv.Perm.swap_induction_on' with
  | one => exact ⟨⟨idx a, (start _ ha).1⟩, (start _ ha).2⟩
  | mul_swap f x y hxy ih =>
    by_cases hx : x = 0
    · subst x
      exact shift f y hxy.symm ih
    by_cases hy : y = 0
    · subst y
      rw [Equiv.swap_comm]
      exact shift f x hx ih
    have t := shift _ y hy (shift _ x hx (shift f y hy ih))
    have hs : Equiv.swap 0 y * Equiv.swap 0 x * Equiv.swap 0 y = Equiv.swap x y := by
      rw [Equiv.swap_comm 0 x, Equiv.swap_mul_swap_mul_swap hx hxy, Equiv.swap_comm y x]
    rwa [mul_assoc f, mul_assoc f, hs] at t

-- The bit at n selects secondary graph ranks n mod 1241 and n mod 1242.
-- U omits the unused last rank of the second period. L and K are lists of
-- equal-size cuts for the first and secondary projections respectively.
-- The three bad tests and conflict exclude impossible triples. For 5905
-- the bridge test will also rule out a mixture in L2e.
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
theorem L2d_verify (a : ℕ) (ha : a ∈ ([656,920,1880,1884,2012,4060,5905] : List ℕ)) :
  let Z := fun i j : C =>
    let u := bitIndex (min i j) (max i j)
    if i = j then (0 : ℕ) else
    if u = 0 then 6766683931678494346115039581161469342160464975127464136624581855891215929838371265969435324410509212061902565733326991454173217355771117939160652004255829587837777318697504290835051623025324513574479132557438293727574673497481862683017972772312807819597873713302923170690262152024522257831163124285243633805103987708310163660692998176185733856661857342506360253158335053828 else
    if u = 1 then 12831348963680246589375420941800096199122204470845564368545946817846130281552434153036058361621526200490790330141435821076589221600012458902086040115061794331444848024442806999263413753828554793809474120296238458397611838398123913153226195516616684718600049788339699113073629435726350309080459527945608746929931859216029256646302632520186793836110565776131291756610935324680 else
    if u = 2 then 22996440684119651313676153460305720915415111438456896896109856687095242164445098081008602760402738849177393099604732410997316165576352000749355226731385735864635783480716345082231077812232941891553016444148892220440391028957588323424480037206282578258898913054371715433121585507386264520039574529378163957374117099954978151782936236977621668921994585970349834186129707892768 else
    if u = 3 then 33684327378112200203659720788072559594642250645155111572311826740951908038251084210824488056400061218354759000751476269458708889029790121700067311593175579199724794978641370944518500734713283990487793152904792268736080137162023233772043245183792272603332059368104189188763668575701098392151357602720835066876365957789390069519749049562222144413532695952200195224576100139520 else
    if u = 4 then 37308601680383437294961833211570961291019375619497349599616075556561348262457088834135955413597507279073597337249449739190903572006260983449402017924924605566926549763903691624880962048011561404641316307475297466222496098868957968292155054955311108066155930252056624703159230607830770150553593210025798477124912129349873074302526107058430659873853445143820336843798112911360 else
    if u = 5 then 18192959059610735598160448745328008404745557330535438009355191136260633888046862674420136448897050245902795227838628993047475462502434595766775815586506979598080338151068280617639283736226488506934658486232259073406838126184981746949909306395284185515615036177129364147462202920298166644934818871420089631580181532865866357908835652187408883361130082511017766273004580372482 else
    if u = 6 then 27029172909898134554945262739339860752870345767253015399713498711115878538613995413428863128596988627332889118863968046050256231975812721622606299862538752075629850368630393457044272714126428522119815377245556665409496980153380027196614666906640763138781491306707237760537947712612253260899456231486728161201940339046717578031718903267121802556244906567679643378194030002192 else
    if u = 7 then 30542508923154460618477178222049249058793920026581030269274180385701498625524583354228063016520216191337486639437121272672388342369544962741417710009193119306695164124311441464072329241332327281600084283448366512534862204600709800594563786804959706730752120096020451591527146853339794758360038080967315555062459177105182879303847274401682380210699239153323302968001172799552 else
    if u = 8 then 31060178583850355919938120049230827677189725044062603130280523991904289106507370128614683184157880126586703225115942132538687682240465231569396400516940009095136161682348940801738914943269829297565601990005202921588542426510524491302801866304329568549461809796032246285052839928309873965411007160092893824283390541593734466252010769209343719197830106231941477622283638210688 else
    if u = 9 then 30412944834257068073989015709556986474220221478640152862290891018289314664397721134625783497781754067511383833073360742781622243938528346052149285120904023476657370072853356233034066085951663872803834726586184032635554235578068702191697911428811034472132718707396434282939677603248185950131999970694968476538064748824245997925139503949035285820467463415506444708897635696896 else
    if u = 10 then 26839674459769234239184215872206497906197664908763922445207648151565094442736800291593542625016247477956282556070485469942578022043641863707123566541394829128512277037255284098456743605354401023879101712497569189245732899597939687598255160447553978951734589050851828397883023215458859606793841827535263997140473420252466210375940020702869122095958408266082397525358258684928 else
    if u = 11 then 25282044317965169450289003849860318975214700923117301793541820078297135629518080007752081577400608480954919057920936882112419598342757645107945658006833651787383755873472897068496229430080298984339527865214704537185236699833036062618204276355116544838385481506683417632545402544314880381131905080042931334618973110841123411468409527671068322825706496733306550328760299685888 else
    if u = 12 then 17859886481363741452973385508354734631244422795154287106985010780696382506864403390672601197701658735126049639207341279565767787838936480841042328301575923129989194636911749595822699940335355263179624094421064262946721825499211948365229368063562855601389523583593577831636976434797278374820405327593940501503596023527446755626626794124985277394011201881175198925484845961216 else
    if u = 13 then 15271755334747697742774306027539302755728536043963701974133828644126171930880896427466857197600122467409650392329421969803787677194531763755134671984286529906769457992647222836111723695162836027538892764732473926251584555704690798542420304338160949514813498822614624654581063382279058275522067555259432520571784801620345550336712476390499630746683381082887644899250672771072 else
    if u = 14 then 4659026802862980950019879171580360357916908918763285054702219518880168592228507062743518140877621747366064522845826796302861385369796796183902075543521289609901269654144877367785755092056110579932514852214933742320231545946024296769871484682127284223134127913575230209785632615583999158927591762843764334888282950004407309542445303795086986288946790343665309914844597616640 else
    0
  let M : ℕ := 37863836749836624519685721051661259620651479953327743006663194502484140901918582305414891167792390423864786913161082367104801956308029685263277065823762123645244819709025429128413430784343673323490611018360672641799356146108642674174931683289089925743976985823695688250657636112607074957864437464351986304380362074117499822761840592495218793034615416125400882715419475968000
  let S : ℕ := 14648799354299942656060207982074679888004169586565288768809301522732109238738010477505112901969297414032117388965518356818053994277243032182277630820260282475892335208531366990309468845246497644049337964210537694083941136625837843775443963493167839313921
  let E : ℕ := 480466413924694555538017430095218397606645364456712074973290486986560836742860088621704667923597106164579237395752429479771014111450635947183862870171620649177776820454172079592947853790659429151345267686261553420310434022416368845990124225084335735789584384
  let grid := fun (d x : ℕ) => Nat.rec (motive := fun _ => ℕ) (x % 2^d)
    (fun k f => f ||| (f <<< (2^k * d))) 11
  let B := fun i j => grid 1241 (Z i j)
  let D := fun i j => grid 1242 (Z i j)
  let mb := grid 1241 M
  let md := grid 1242 M
  let sb := grid 1241 S
  let sd := grid 1242 S
  let eb := grid 1241 E
  let U : ℕ := (2^(1241*1242) - 1) &&& grid 1242 (2^1241 - 1)
  let neg := fun t : ℕ => U ^^^ t
  let any6 := fun f : C → ℕ =>
    f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
  let rel := fun (G : C → C → ℕ) (m : ℕ) (i j : C) => if i = j then neg m else G i j
  let A := fun i j => if marked a i j then U else 0
  let ma := if a = 5905 then 0 else U
  let ab := rel A ma
  let bb := rel B mb
  let db := rel D md
  let L : List (ℕ × ℕ) :=
    if a = 656 then [(62,62),(24,20),(10,24),(6,20),(35,35),(13,13),(1,1),(28,28),(39,53),(43,39),(43,57),(50,50)] else
    if a = 920 then [(56,11),(52,7),(46,60),(25,52),(18,3),(41,7),(56,21),(56,38),(15,29),(11,37),(3,17),(11,38),(25,7),(26,52),(34,48),(42,7),(56,22),(60,45)] else
    if a = 1880 then [(38,56),(22,56),(11,56),(25,7),(44,7),(50,7),(56,38),(37,41),(7,25),(7,41),(7,52),(22,26),(56,13),(56,19)] else
    if a = 1884 then [(38,56),(22,56),(52,7),(50,7),(56,37),(49,7),(14,56),(58,43),(39,43),(36,9),(54,27),(48,17),(34,34),(61,31),(7,25),(7,41),(7,49),(20,5),(20,24),(26,7),(29,29),(32,2),(46,15),(56,11),(56,13),(56,14)] else
    if a = 2012 then [(38,56),(52,7),(56,11),(41,7),(42,7),(22,56),(14,56),(7,25),(7,41),(7,49),(56,21),(56,22)] else
    if a = 4060 then [(37,56),(41,7),(22,56),(52,7),(14,56),(42,7),(24,17),(43,58),(48,20),(5,20),(7,26),(7,41),(7,49),(43,15),(46,39),(56,11),(56,21),(56,22)] else
    [(60,60),(16,16),(59,59),(3,3),(4,4),(47,47)]
  let K : List (ℕ × ℕ) :=
    if a = 656 then [(62,62),(33,33),(31,31),(47,47),(59,59),(35,28),(22,41),(37,26)] else
    if a = 920 then [(15,15),(44,19),(28,35),(60,60),(39,51),(19,44)] else
    if a = 1880 then [(61,61),(59,59),(25,38),(41,22),(22,41),(49,14),(44,19),(10,10),(33,33),(20,20),(3,40)] else
    if a = 1884 then [(50,13),(37,26),(26,37),(42,21),(25,38),(43,43),(29,29),(54,43),(20,9)] else
    if a = 2012 then [(38,25),(37,26),(19,44),(28,35),(41,22),(59,59),(31,31)] else
    if a = 4060 then [(42,21),(52,11),(25,38),(19,44),(22,41),(37,26)] else
    [(55,55),(31,31),(61,61),(47,47),(59,59),(62,62)]
  let rainbow : List (C × C × C × C × C × C) :=
    [(0,1,2,3,4,5),(0,1,2,4,3,5),(0,1,2,5,3,4),(0,1,3,4,2,5),(0,1,3,5,2,4),(0,1,4,5,2,3),
    (0,2,1,3,4,5),(0,2,1,4,3,5),(0,2,1,5,3,4),(0,2,3,4,1,5),(0,2,3,5,1,4),(0,2,4,5,1,3),
    (0,3,1,2,4,5),(0,3,1,4,2,5),(0,3,1,5,2,4),(0,3,2,4,1,5),(0,3,2,5,1,4),(0,3,4,5,1,2),
    (0,4,1,2,3,5),(0,4,1,3,2,5),(0,4,1,5,2,3),(0,4,2,3,1,5),(0,4,2,5,1,3),(0,4,3,5,1,2),
    (0,5,1,2,3,4),(0,5,1,3,2,4),(0,5,1,4,2,3),(0,5,2,3,1,4),(0,5,2,4,1,3),(0,5,3,4,1,2),
    (1,2,0,3,4,5),(1,2,0,4,3,5),(1,2,0,5,3,4),(1,2,3,4,0,5),(1,2,3,5,0,4),(1,2,4,5,0,3),
    (1,3,0,2,4,5),(1,3,0,4,2,5),(1,3,0,5,2,4),(1,3,2,4,0,5),(1,3,2,5,0,4),(1,3,4,5,0,2),
    (1,4,0,2,3,5),(1,4,0,3,2,5),(1,4,0,5,2,3),(1,4,2,3,0,5),(1,4,2,5,0,3),(1,4,3,5,0,2),
    (1,5,0,2,3,4),(1,5,0,3,2,4),(1,5,0,4,2,3),(1,5,2,3,0,4),(1,5,2,4,0,3),(1,5,3,4,0,2),
    (2,3,0,1,4,5),(2,3,0,4,1,5),(2,3,0,5,1,4),(2,3,1,4,0,5),(2,3,1,5,0,4),(2,3,4,5,0,1),
    (2,4,0,1,3,5),(2,4,0,3,1,5),(2,4,0,5,1,3),(2,4,1,3,0,5),(2,4,1,5,0,3),(2,4,3,5,0,1),
    (2,5,0,1,3,4),(2,5,0,3,1,4),(2,5,0,4,1,3),(2,5,1,3,0,4),(2,5,1,4,0,3),(2,5,3,4,0,1),
    (3,4,0,1,2,5),(3,4,0,2,1,5),(3,4,0,5,1,2),(3,4,1,2,0,5),(3,4,1,5,0,2),(3,4,2,5,0,1),
    (3,5,0,1,2,4),(3,5,0,2,1,4),(3,5,0,4,1,2),(3,5,1,2,0,4),(3,5,1,4,0,2),(3,5,2,4,0,1),
    (4,5,0,1,2,3),(4,5,0,2,1,3),(4,5,0,3,1,2),(4,5,1,2,0,3),(4,5,1,3,0,2),(4,5,2,3,0,1)]
  let splits : List ℕ := [7, 11, 19, 35, 13, 21, 37, 25, 41, 49]
  let conflict := rainbow.foldr (fun v t =>
    (A v.1 v.2.1 &&& B v.2.2.1 v.2.2.2.1 &&& D v.2.2.2.2.1 v.2.2.2.2.2) ||| t) 0
  let bad := fun (G W X Y : C → C → ℕ) (ls : List (ℕ × ℕ)) =>
    let pos := fun i j => W i j &&& any6 (fun k => X i k &&& Y j k)
    let exit := fun (v : ℕ × ℕ) => any6 fun i =>
      if v.1.testBit i.val then
        any6 (fun j => if v.2.testBit j.val then 0 else pos i j)
      else 0
    let can := fun (i j : C) => pos i j &&&
      neg (ls.foldr (fun v t =>
        (if v.1.testBit i.val || !(v.2.testBit j.val) then 0 else neg (exit v)) ||| t) 0)
    any6 fun i => any6 fun j => G i j &&& neg (can i j ||| can j i)
  let failed := conflict ||| bad A ab bb db L ||| bad B bb ab db K ||| bad D db ab bb K
  let outside := any6 fun i => any6 fun j => (B i j ||| D i j) &&& neg (A i j)
  let bridge := any6 fun i => any6 fun j => any6 fun k =>
    A i j &&& B i k &&& D j k &&& neg (A i k)
  let fits := fun (v : ℕ) => neg (any6 fun i => any6 fun j =>
    if v.testBit i.val = v.testBit j.val then
      A i j ||| (B i j &&& mb) ||| (D i j &&& md)
    else (B i j &&& neg mb) ||| (D i j &&& neg md))
  let splitOK := splits.foldr (fun v t => fits v ||| t) 0
  let target := if a = 5905 then
      mb ||| md ||| neg (bridge ||| (sb &&& sd &&& outside))
    else (mb ^^^ md) &&& splitOK &&& (if a = 656 then neg eb ||| sd else U)
  U &&& neg failed &&& neg target = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

-- Interpret the zero result at a single bit. Every exclusion used here
-- follows from compatibility or from positive entries of the actual cube.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem L2d_decode {T : Cube} (h : Admissible {Q | Candidate 6 Q} T)
    (a : ℕ) (ha : a ∈ ([656,920,1880,1884,2012,4060,5905] : List ℕ))
    (g : Perm) (hg : ∀ i j : C, i < j → (Edge (xy T) (g i) (g j) ↔ a.testBit (bitIndex i j) = true))
    (hp : PM (xy T) ↔ a ≠ 5905)
    (B D : C → C → ℕ) (mb md sb sd eb U n : ℕ)
    (hu : U.testBit n = true)
    (hb : ∀ i j, (B i j).testBit n = true ↔ Edge (xz T) (g i) (g j))
    (hd : ∀ i j, (D i j).testBit n = true ↔ Edge (yz T) (g i) (g j))
    (hmb : mb.testBit n = true ↔ PM (xz T)) (hmd : md.testBit n = true ↔ PM (yz T))
    (hsb : sb.testBit n = true ↔ Small (xz T)) (hsd : sd.testBit n = true ↔ Small (yz T))
    (heb : Shape (xz T) 656 → eb.testBit n = true) :
  let neg := fun t : ℕ => U ^^^ t
  let any6 := fun f : C → ℕ =>
    f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
  let rel := fun (G : C → C → ℕ) (m : ℕ) (i j : C) => if i = j then neg m else G i j
  let A := fun i j => if marked a i j then U else 0
  let ma := if a = 5905 then 0 else U
  let ab := rel A ma
  let bb := rel B mb
  let db := rel D md
  let L : List (ℕ × ℕ) :=
    if a = 656 then [(62,62),(24,20),(10,24),(6,20),(35,35),(13,13),(1,1),(28,28),(39,53),(43,39),(43,57),(50,50)] else
    if a = 920 then [(56,11),(52,7),(46,60),(25,52),(18,3),(41,7),(56,21),(56,38),(15,29),(11,37),(3,17),(11,38),(25,7),(26,52),(34,48),(42,7),(56,22),(60,45)] else
    if a = 1880 then [(38,56),(22,56),(11,56),(25,7),(44,7),(50,7),(56,38),(37,41),(7,25),(7,41),(7,52),(22,26),(56,13),(56,19)] else
    if a = 1884 then [(38,56),(22,56),(52,7),(50,7),(56,37),(49,7),(14,56),(58,43),(39,43),(36,9),(54,27),(48,17),(34,34),(61,31),(7,25),(7,41),(7,49),(20,5),(20,24),(26,7),(29,29),(32,2),(46,15),(56,11),(56,13),(56,14)] else
    if a = 2012 then [(38,56),(52,7),(56,11),(41,7),(42,7),(22,56),(14,56),(7,25),(7,41),(7,49),(56,21),(56,22)] else
    if a = 4060 then [(37,56),(41,7),(22,56),(52,7),(14,56),(42,7),(24,17),(43,58),(48,20),(5,20),(7,26),(7,41),(7,49),(43,15),(46,39),(56,11),(56,21),(56,22)] else
    [(60,60),(16,16),(59,59),(3,3),(4,4),(47,47)]
  let K : List (ℕ × ℕ) :=
    if a = 656 then [(62,62),(33,33),(31,31),(47,47),(59,59),(35,28),(22,41),(37,26)] else
    if a = 920 then [(15,15),(44,19),(28,35),(60,60),(39,51),(19,44)] else
    if a = 1880 then [(61,61),(59,59),(25,38),(41,22),(22,41),(49,14),(44,19),(10,10),(33,33),(20,20),(3,40)] else
    if a = 1884 then [(50,13),(37,26),(26,37),(42,21),(25,38),(43,43),(29,29),(54,43),(20,9)] else
    if a = 2012 then [(38,25),(37,26),(19,44),(28,35),(41,22),(59,59),(31,31)] else
    if a = 4060 then [(42,21),(52,11),(25,38),(19,44),(22,41),(37,26)] else
    [(55,55),(31,31),(61,61),(47,47),(59,59),(62,62)]
  let rainbow : List (C × C × C × C × C × C) :=
    [(0,1,2,3,4,5),(0,1,2,4,3,5),(0,1,2,5,3,4),(0,1,3,4,2,5),(0,1,3,5,2,4),(0,1,4,5,2,3),
    (0,2,1,3,4,5),(0,2,1,4,3,5),(0,2,1,5,3,4),(0,2,3,4,1,5),(0,2,3,5,1,4),(0,2,4,5,1,3),
    (0,3,1,2,4,5),(0,3,1,4,2,5),(0,3,1,5,2,4),(0,3,2,4,1,5),(0,3,2,5,1,4),(0,3,4,5,1,2),
    (0,4,1,2,3,5),(0,4,1,3,2,5),(0,4,1,5,2,3),(0,4,2,3,1,5),(0,4,2,5,1,3),(0,4,3,5,1,2),
    (0,5,1,2,3,4),(0,5,1,3,2,4),(0,5,1,4,2,3),(0,5,2,3,1,4),(0,5,2,4,1,3),(0,5,3,4,1,2),
    (1,2,0,3,4,5),(1,2,0,4,3,5),(1,2,0,5,3,4),(1,2,3,4,0,5),(1,2,3,5,0,4),(1,2,4,5,0,3),
    (1,3,0,2,4,5),(1,3,0,4,2,5),(1,3,0,5,2,4),(1,3,2,4,0,5),(1,3,2,5,0,4),(1,3,4,5,0,2),
    (1,4,0,2,3,5),(1,4,0,3,2,5),(1,4,0,5,2,3),(1,4,2,3,0,5),(1,4,2,5,0,3),(1,4,3,5,0,2),
    (1,5,0,2,3,4),(1,5,0,3,2,4),(1,5,0,4,2,3),(1,5,2,3,0,4),(1,5,2,4,0,3),(1,5,3,4,0,2),
    (2,3,0,1,4,5),(2,3,0,4,1,5),(2,3,0,5,1,4),(2,3,1,4,0,5),(2,3,1,5,0,4),(2,3,4,5,0,1),
    (2,4,0,1,3,5),(2,4,0,3,1,5),(2,4,0,5,1,3),(2,4,1,3,0,5),(2,4,1,5,0,3),(2,4,3,5,0,1),
    (2,5,0,1,3,4),(2,5,0,3,1,4),(2,5,0,4,1,3),(2,5,1,3,0,4),(2,5,1,4,0,3),(2,5,3,4,0,1),
    (3,4,0,1,2,5),(3,4,0,2,1,5),(3,4,0,5,1,2),(3,4,1,2,0,5),(3,4,1,5,0,2),(3,4,2,5,0,1),
    (3,5,0,1,2,4),(3,5,0,2,1,4),(3,5,0,4,1,2),(3,5,1,2,0,4),(3,5,1,4,0,2),(3,5,2,4,0,1),
    (4,5,0,1,2,3),(4,5,0,2,1,3),(4,5,0,3,1,2),(4,5,1,2,0,3),(4,5,1,3,0,2),(4,5,2,3,0,1)]
  let splits : List ℕ := [7, 11, 19, 35, 13, 21, 37, 25, 41, 49]
  let conflict := rainbow.foldr (fun v t =>
    (A v.1 v.2.1 &&& B v.2.2.1 v.2.2.2.1 &&& D v.2.2.2.2.1 v.2.2.2.2.2) ||| t) 0
  let bad := fun (G W X Y : C → C → ℕ) (ls : List (ℕ × ℕ)) =>
    let pos := fun i j => W i j &&& any6 (fun k => X i k &&& Y j k)
    let exit := fun (v : ℕ × ℕ) => any6 fun i =>
      if v.1.testBit i.val then
        any6 (fun j => if v.2.testBit j.val then 0 else pos i j)
      else 0
    let can := fun (i j : C) => pos i j &&&
      neg (ls.foldr (fun v t =>
        (if v.1.testBit i.val || !(v.2.testBit j.val) then 0 else neg (exit v)) ||| t) 0)
    any6 fun i => any6 fun j => G i j &&& neg (can i j ||| can j i)
  let failed := conflict ||| bad A ab bb db L ||| bad B bb ab db K ||| bad D db ab bb K
  let outside := any6 fun i => any6 fun j => (B i j ||| D i j) &&& neg (A i j)
  let bridge := any6 fun i => any6 fun j => any6 fun k =>
    A i j &&& B i k &&& D j k &&& neg (A i k)
  let fits := fun (v : ℕ) => neg (any6 fun i => any6 fun j =>
    if v.testBit i.val = v.testBit j.val then
      A i j ||| (B i j &&& mb) ||| (D i j &&& md)
    else (B i j &&& neg mb) ||| (D i j &&& neg md))
  let splitOK := splits.foldr (fun v t => fits v ||| t) 0
  let target := if a = 5905 then
      mb ||| md ||| neg (bridge ||| (sb &&& sd &&& outside))
    else (mb ^^^ md) &&& splitOK &&& (if a = 656 then neg eb ||| sd else U)
  U &&& neg failed &&& neg target = 0
  → (a ≠ 5905 → (PM (yz T) ↔ ¬ PM (xz T)) ∧
    (∃ F : Finset C, F.card = 3 ∧ Respects F (xy T) ∧ Respects F (xz T) ∧ Respects F (yz T)) ∧
    (a = 656 → Shape (xz T) 656 → Small (yz T))) ∧
  (a = 5905 → ¬ PM (xz T) → ¬ PM (yz T) →
    (Small (xz T) → Small (yz T) → ∀ i j, Edge (xz T) i j ∨ Edge (yz T) i j → Edge (xy T) i j) ∧
    (∀ i j k, Edge (xy T) i j → Edge (xz T) i k → Edge (yz T) j k → Edge (xy T) i k)) := by
  intro neg any6 rel A ma ab bb db L K rainbow splits conflict bad failed outside bridge fits splitOK target calcOk
  have ha' (i j) : (A i j).testBit n = true ↔ Edge (xy T) (g i) (g j) := by
    rw [L2d_edge hg]
    unfold A
    by_cases hx : marked a i j = true <;> simp [hx, hu]
  have hma : ma.testBit n = true ↔ PM (xy T) := by
    rw [hp]
    unfold ma
    by_cases hx : a = 5905 <;> simp [hx, hu]
  have inv (x : ℕ) : (neg x).testBit n = true ↔ ¬ x.testBit n = true := L2d_not hu x
  have join (f : C → ℕ) : (any6 f).testBit n = true ↔ ∃ i, (f i).testBit n = true :=
    L2d_any f n
  have pos {P : PairTable} (hc : Candidate 6 P) (G : C → C → ℕ) (m : ℕ)
      (he : ∀ i j, (G i j).testBit n = true ↔ Edge P (g i) (g j))
      (hm : m.testBit n = true ↔ PM P) (i j : C) (hij : 0 < P (g i) (g j)) :
      (rel G m i j).testBit n = true ∧ (rel G m j i).testBit n = true := by
    unfold rel
    by_cases eq : i = j
    · subst j
      have hn : ¬ PM P := by
        intro hpm
        rw [((L2c hc).2 hpm).1] at hij
        exact lt_irrefl _ hij
      rw [if_pos rfl, inv, hm]
      exact ⟨hn, hn⟩
    rw [if_neg eq, if_neg (Ne.symm eq), he, he]
    exact ⟨⟨g.injective.ne eq, add_pos_of_pos_of_nonneg hij (hc.1.1 _ _)⟩,
      ⟨g.injective.ne (Ne.symm eq), add_pos_of_nonneg_of_pos (hc.1.1 _ _) hij⟩⟩
  have cp : Candidate 6 (xy T) := h.2.1
  have cq : Candidate 6 (xz T) := h.2.2.1
  have cr : Candidate 6 (yz T) := h.2.2.2.1
  have pa := pos cp A ma ha' hma
  have pb := pos cq B mb hb hmb
  have pd := pos cr D md hd hmd
  obtain ⟨lp, lq, lr⟩ := L2d_link h.1
  have hl : ∀ v ∈ L, (Finset.univ.filter (fun i : C => v.1.testBit i.val = true)).card =
      (Finset.univ.filter (fun i : C => v.2.testBit i.val = true)).card := by
    unfold L
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hk : ∀ v ∈ K, (Finset.univ.filter (fun i : C => v.1.testBit i.val = true)).card =
      (Finset.univ.filter (fun i : C => v.2.testBit i.val = true)).card := by
    unfold K
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have ga : ¬ (bad A ab bb db L).testBit n = true := by
    refine L2d_feasible cp.1 g A ab bb db L U n hu hl ha' ?_
    intro i j hij
    obtain ⟨k, hk, hk'⟩ := lp _ _ hij
    obtain ⟨w, rfl⟩ := g.surjective k
    exact ⟨(pa i j hij).1, w, (pb i w hk).1, (pd j w hk').1⟩
  have gb : ¬ (bad B bb ab db K).testBit n = true := by
    refine L2d_feasible cq.1 g B bb ab db K U n hu hk hb ?_
    intro i k hik
    obtain ⟨j, hj, hj'⟩ := lq _ _ hik
    obtain ⟨w, rfl⟩ := g.surjective j
    exact ⟨(pb i k hik).1, w, (pa i w hj).1, (pd w k hj').2⟩
  have gd : ¬ (bad D db ab bb K).testBit n = true := by
    refine L2d_feasible cr.1 g D db ab bb K U n hu hk hd ?_
    intro j k hjk
    obtain ⟨i, hi, hi'⟩ := lr _ _ hjk
    obtain ⟨w, rfl⟩ := g.surjective i
    exact ⟨(pd j k hjk).1, w, (pa w j hi).2, (pb w k hi').2⟩
  have gc : ¬ conflict.testBit n = true := by
    have valid : ∀ v ∈ rainbow, ∀ i j : C,
        ![v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2] i =
        ![v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2] j → i = j := by
      unfold rainbow
      decide +kernel
    intro hx
    obtain ⟨v, hv, hm⟩ := (L2d_bits rainbow (fun v =>
      A v.1 v.2.1 &&& B v.2.2.1 v.2.2.2.1 &&& D v.2.2.2.2.1 v.2.2.2.2.2) n).mp hx
    simp only [Nat.testBit_and, Bool.and_eq_true, ha', hb, hd] at hm
    let f : C → C := ![v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2]
    have hin : Function.Injective f := fun _ _ hh => valid v hv _ _ hh
    exact h.2.2.2.2 ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin)).trans g,
      hm.1.1, hm.1.2, hm.2⟩
  have nf : ¬ failed.testBit n = true := by
    simp [failed, Nat.testBit_or, gc, ga, gb, gd]
  have yes : target.testBit n = true := by
    by_contra hn
    have hc := (show (U &&& neg failed &&& neg target).testBit n = true by
      rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true, inv, inv]
      exact ⟨⟨hu, nf⟩, hn⟩)
    rw [calcOk, Nat.zero_testBit] at hc
    contradiction
  constructor
  · intro hne
    have hpm := hp.mpr hne
    unfold target at yes
    rw [if_neg hne, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true] at yes
    have parity : PM (yz T) ↔ ¬ PM (xz T) := by
      rw [← hmb, ← hmd]
      have hy := yes.1.1
      rw [Nat.testBit_xor] at hy
      have aux : ∀ x y : Bool, (x ^^ y) = true → (y = true ↔ ¬ x = true) := by decide
      exact aux _ _ hy
    refine ⟨parity, ?_, ?_⟩
    · obtain ⟨v, hv, hfit⟩ := (L2d_bits splits fits n).mp yes.1.2
      have size : ∀ v ∈ splits, (Finset.univ.filter (fun i : C => v.testBit i.val = true)).card = 3 := by
        unfold splits
        decide +kernel
      refine ⟨(Finset.univ.filter (fun i : C => v.testBit i.val = true)).image g,
        (Finset.card_image_of_injective _ g.injective).trans (size v hv), ?_⟩
      unfold fits at hfit
      simp only [inv, join, not_exists] at hfit
      have rule (i j : C) :
          (Edge (xy T) (g i) (g j) → (v.testBit i.val = v.testBit j.val ↔ ¬ PM (xy T))) ∧
          (Edge (xz T) (g i) (g j) → (v.testBit i.val = v.testBit j.val ↔ ¬ PM (xz T))) ∧
          (Edge (yz T) (g i) (g j) → (v.testBit i.val = v.testBit j.val ↔ ¬ PM (yz T))) := by
        have hf := hfit i j
        by_cases hsame : v.testBit i.val = v.testBit j.val
        · rw [if_pos hsame] at hf
          simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true, ha', hb,
            hd, hmb, hmd] at hf
          exact ⟨fun h' => (hf (Or.inl (Or.inl h'))).elim,
            fun h' => ⟨fun _ h'' => hf (Or.inl (Or.inr ⟨h', h''⟩)), fun _ => hsame⟩,
            fun h' => ⟨fun _ h'' => hf (Or.inr ⟨h', h''⟩), fun _ => hsame⟩⟩
        · rw [if_neg hsame] at hf
          simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
            inv, hb, hd, hmb, hmd] at hf
          exact ⟨fun _ => ⟨fun hh => (hsame hh).elim, fun nn => (nn hpm).elim⟩,
            fun h' => ⟨fun hh => (hsame hh).elim, fun nn => (hf (Or.inl ⟨h', nn⟩)).elim⟩,
            fun h' => ⟨fun hh => (hsame hh).elim, fun nn => (hf (Or.inr ⟨h', nn⟩)).elim⟩⟩
      exact ⟨L2d_respect cp g v (fun i j => (rule i j).1),
        L2d_respect cq g v (fun i j => (rule i j).2.1),
        L2d_respect cr g v (fun i j => (rule i j).2.2)⟩
    · intro ha8 hb8
      have small := yes.2
      rw [if_pos ha8, Nat.testBit_or, Bool.or_eq_true, inv, hsd] at small
      exact small.resolve_left (fun hnot => hnot (heb hb8))
  intro ht hn hn'
  unfold target at yes
  rw [if_pos ht, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
    hmb, hmd, inv] at yes
  have keep := yes.resolve_left (show ¬ (PM (xz T) ∨ PM (yz T)) by exact fun hpm => hpm.elim hn hn')
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
    Nat.testBit_and, Bool.and_eq_true, hsb, hsd] at keep
  constructor
  · intro hq hr i j he
    obtain ⟨u, rfl⟩ := g.surjective i
    obtain ⟨v, rfl⟩ := g.surjective j
    by_contra hx
    apply keep
    right
    refine ⟨⟨hq, hr⟩, ?_⟩
    simp only [outside, join, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true,
      hb, hd, inv, ha']
    exact ⟨u, v, he, hx⟩
  intro i j k hij hik hjk
  obtain ⟨u, rfl⟩ := g.surjective i
  obtain ⟨v, rfl⟩ := g.surjective j
  obtain ⟨w, rfl⟩ := g.surjective k
  by_contra hx
  apply keep
  left
  simp only [bridge, join, Nat.testBit_and, Bool.and_eq_true, hb, hd, inv, ha']
  exact ⟨u, v, w, ⟨⟨hij, hik⟩, hjk⟩, hx⟩

-- Relabel the first projection by g. Find ranks for the other two in the
-- same coordinates and use coverage of the product to select the bit.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem L2d_core {T : Cube} (h : Admissible {Q | Candidate 6 Q} T)
    (a : ℕ) (ha : a ∈ ([656,920,1880,1884,2012,4060,5905] : List ℕ))
    (g : Perm) (hg : ∀ i j : C, i < j → (Edge (xy T) (g i) (g j) ↔ a.testBit (bitIndex i j) = true))
    (hp : PM (xy T) ↔ a ≠ 5905) :
    (a ≠ 5905 → (PM (yz T) ↔ ¬ PM (xz T)) ∧
    (∃ F : Finset C, F.card = 3 ∧ Respects F (xy T) ∧ Respects F (xz T) ∧ Respects F (yz T)) ∧
    (a = 656 → Shape (xz T) 656 → Small (yz T))) ∧
  (a = 5905 → ¬ PM (xz T) → ¬ PM (yz T) →
    (Small (xz T) → Small (yz T) → ∀ i j, Edge (xz T) i j ∨ Edge (yz T) i j → Edge (xy T) i j) ∧
    (∀ i j k, Edge (xy T) i j → Edge (xz T) i k → Edge (yz T) j k → Edge (xy T) i k)) := by
  let Z := fun i j : C =>
    let u := bitIndex (min i j) (max i j)
    if i = j then (0 : ℕ) else
    if u = 0 then 6766683931678494346115039581161469342160464975127464136624581855891215929838371265969435324410509212061902565733326991454173217355771117939160652004255829587837777318697504290835051623025324513574479132557438293727574673497481862683017972772312807819597873713302923170690262152024522257831163124285243633805103987708310163660692998176185733856661857342506360253158335053828 else
    if u = 1 then 12831348963680246589375420941800096199122204470845564368545946817846130281552434153036058361621526200490790330141435821076589221600012458902086040115061794331444848024442806999263413753828554793809474120296238458397611838398123913153226195516616684718600049788339699113073629435726350309080459527945608746929931859216029256646302632520186793836110565776131291756610935324680 else
    if u = 2 then 22996440684119651313676153460305720915415111438456896896109856687095242164445098081008602760402738849177393099604732410997316165576352000749355226731385735864635783480716345082231077812232941891553016444148892220440391028957588323424480037206282578258898913054371715433121585507386264520039574529378163957374117099954978151782936236977621668921994585970349834186129707892768 else
    if u = 3 then 33684327378112200203659720788072559594642250645155111572311826740951908038251084210824488056400061218354759000751476269458708889029790121700067311593175579199724794978641370944518500734713283990487793152904792268736080137162023233772043245183792272603332059368104189188763668575701098392151357602720835066876365957789390069519749049562222144413532695952200195224576100139520 else
    if u = 4 then 37308601680383437294961833211570961291019375619497349599616075556561348262457088834135955413597507279073597337249449739190903572006260983449402017924924605566926549763903691624880962048011561404641316307475297466222496098868957968292155054955311108066155930252056624703159230607830770150553593210025798477124912129349873074302526107058430659873853445143820336843798112911360 else
    if u = 5 then 18192959059610735598160448745328008404745557330535438009355191136260633888046862674420136448897050245902795227838628993047475462502434595766775815586506979598080338151068280617639283736226488506934658486232259073406838126184981746949909306395284185515615036177129364147462202920298166644934818871420089631580181532865866357908835652187408883361130082511017766273004580372482 else
    if u = 6 then 27029172909898134554945262739339860752870345767253015399713498711115878538613995413428863128596988627332889118863968046050256231975812721622606299862538752075629850368630393457044272714126428522119815377245556665409496980153380027196614666906640763138781491306707237760537947712612253260899456231486728161201940339046717578031718903267121802556244906567679643378194030002192 else
    if u = 7 then 30542508923154460618477178222049249058793920026581030269274180385701498625524583354228063016520216191337486639437121272672388342369544962741417710009193119306695164124311441464072329241332327281600084283448366512534862204600709800594563786804959706730752120096020451591527146853339794758360038080967315555062459177105182879303847274401682380210699239153323302968001172799552 else
    if u = 8 then 31060178583850355919938120049230827677189725044062603130280523991904289106507370128614683184157880126586703225115942132538687682240465231569396400516940009095136161682348940801738914943269829297565601990005202921588542426510524491302801866304329568549461809796032246285052839928309873965411007160092893824283390541593734466252010769209343719197830106231941477622283638210688 else
    if u = 9 then 30412944834257068073989015709556986474220221478640152862290891018289314664397721134625783497781754067511383833073360742781622243938528346052149285120904023476657370072853356233034066085951663872803834726586184032635554235578068702191697911428811034472132718707396434282939677603248185950131999970694968476538064748824245997925139503949035285820467463415506444708897635696896 else
    if u = 10 then 26839674459769234239184215872206497906197664908763922445207648151565094442736800291593542625016247477956282556070485469942578022043641863707123566541394829128512277037255284098456743605354401023879101712497569189245732899597939687598255160447553978951734589050851828397883023215458859606793841827535263997140473420252466210375940020702869122095958408266082397525358258684928 else
    if u = 11 then 25282044317965169450289003849860318975214700923117301793541820078297135629518080007752081577400608480954919057920936882112419598342757645107945658006833651787383755873472897068496229430080298984339527865214704537185236699833036062618204276355116544838385481506683417632545402544314880381131905080042931334618973110841123411468409527671068322825706496733306550328760299685888 else
    if u = 12 then 17859886481363741452973385508354734631244422795154287106985010780696382506864403390672601197701658735126049639207341279565767787838936480841042328301575923129989194636911749595822699940335355263179624094421064262946721825499211948365229368063562855601389523583593577831636976434797278374820405327593940501503596023527446755626626794124985277394011201881175198925484845961216 else
    if u = 13 then 15271755334747697742774306027539302755728536043963701974133828644126171930880896427466857197600122467409650392329421969803787677194531763755134671984286529906769457992647222836111723695162836027538892764732473926251584555704690798542420304338160949514813498822614624654581063382279058275522067555259432520571784801620345550336712476390499630746683381082887644899250672771072 else
    if u = 14 then 4659026802862980950019879171580360357916908918763285054702219518880168592228507062743518140877621747366064522845826796302861385369796796183902075543521289609901269654144877367785755092056110579932514852214933742320231545946024296769871484682127284223134127913575230209785632615583999158927591762843764334888282950004407309542445303795086986288946790343665309914844597616640 else
    0
  let M : ℕ := 37863836749836624519685721051661259620651479953327743006663194502484140901918582305414891167792390423864786913161082367104801956308029685263277065823762123645244819709025429128413430784343673323490611018360672641799356146108642674174931683289089925743976985823695688250657636112607074957864437464351986304380362074117499822761840592495218793034615416125400882715419475968000
  let S : ℕ := 14648799354299942656060207982074679888004169586565288768809301522732109238738010477505112901969297414032117388965518356818053994277243032182277630820260282475892335208531366990309468845246497644049337964210537694083941136625837843775443963493167839313921
  let E : ℕ := 480466413924694555538017430095218397606645364456712074973290486986560836742860088621704667923597106164579237395752429479771014111450635947183862870171620649177776820454172079592947853790659429151345267686261553420310434022416368845990124225084335735789584384
  let grid := fun (d x : ℕ) => Nat.rec (motive := fun _ => ℕ) (x % 2^d)
    (fun k f => f ||| (f <<< (2^k * d))) 11
  let B := fun i j => grid 1241 (Z i j)
  let D := fun i j => grid 1242 (Z i j)
  let mb := grid 1241 M
  let md := grid 1242 M
  let sb := grid 1241 S
  let sd := grid 1242 S
  let eb := grid 1241 E
  let U : ℕ := (2^(1241*1242) - 1) &&& grid 1242 (2^1241 - 1)
  have cover (Q : PairTable) (hc : Candidate 6 Q) :
      ∃ t : Fin 1241, (∀ i j, (Z i j).testBit t.val = true ↔ Edge Q (g i) (g j)) ∧
        (M.testBit t.val = true ↔ PM Q) ∧ (S.testBit t.val = true ↔ Small Q) ∧
        (Shape Q 656 → E.testBit t.val = true) := by
    obtain ⟨b, hb, ⟨f, hf⟩, hm, hs, he⟩ := L2d_label hc
    obtain ⟨t, ht, h1, h2, h3⟩ := L2d_rank b hb (g.trans f.symm)
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · intro i j
      have hx := L2d_edge hf ((g.trans f.symm) i) ((g.trans f.symm) j)
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hx
      exact (show (Z i j).testBit t.val = marked b (f.symm (g i)) (f.symm (g j)) from ht i j) ▸ hx.symm
    · change M.testBit t.val = decide (b ∈ ([656,920,1880,1884,2012,4060] : List ℕ)) at h1
      rw [h1, hm]
      simp
    · change S.testBit t.val = decide (b ∈ ([0,36,5905] : List ℕ)) at h2
      rw [h2, hs]
      simp
    · intro hx
      exact h3.trans (decide_eq_true (he hx))
  obtain ⟨q, hq, hmq, hsq, heq⟩ := cover _ h.2.2.1
  obtain ⟨r, hr, hmr, hsr, _⟩ := cover _ h.2.2.2.1
  obtain ⟨n, hn, nq, nr⟩ := L2d_slot q r
  have tq (x : ℕ) : (grid 1241 x).testBit n = x.testBit q.val :=
    L2d_pack _ x _ _ q.isLt nq
  have tr (x : ℕ) : (grid 1242 x).testBit n = x.testBit r.val :=
    L2d_pack _ x _ _ (by have := r.isLt; omega) nr
  have hu : U.testBit n = true := by
    unfold U
    rw [Nat.testBit_and, tr, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [hn, r.isLt]
  have hb (i j) : (B i j).testBit n = true ↔ Edge (xz T) (g i) (g j) := by
    unfold B
    rw [tq]
    exact hq i j
  have hd (i j) : (D i j).testBit n = true ↔ Edge (yz T) (g i) (g j) := by
    unfold D
    rw [tr]
    exact hr i j
  exact L2d_decode h a ha g hg hp B D mb md sb sd eb U n hu hb hd
    (by unfold mb; rw [tq]; exact hmq) (by unfold md; rw [tr]; exact hmr)
    (by unfold sb; rw [tq]; exact hsq) (by unfold sd; rw [tr]; exact hsr)
    (fun he => (tq E).trans (heq he)) (L2d_verify a ha)

theorem L2d_flip {P : PairTable} (hp : Candidate 6 P) :
    let Q : PairTable := fun i j => P j i
    Candidate 6 Q ∧ (PM Q ↔ PM P) ∧ (∀ F, Respects F Q → Respects F P) := by
  intro Q
  have he (i j : C) : Edge Q i j ↔ Edge P i j := by
    unfold Edge Q
    rw [add_comm]
  have label {a} (h : Shape P a) : Shape Q a := by
    obtain ⟨f, hf⟩ := h
    exact ⟨f, fun i j hij => (he _ _).trans (hf _ _ hij)⟩
  have pm : PM Q ↔ PM P := by
    constructor <;> rintro ⟨f, h1, h2, h3⟩ <;> refine ⟨f, ?_, ?_, ?_⟩ <;>
      unfold Q at * <;> rw [add_comm] <;> assumption
  refine ⟨⟨⟨fun i j => hp.1.1 j i, hp.1.2.2, hp.1.2.1⟩, ?_⟩, pm, ?_⟩
  · rcases hp.2 with ⟨a, ha, h⟩|h|h|h|h|h|h|h
    · exact Or.inl ⟨a, ha, label h⟩
    · exact Or.inr (Or.inl ⟨label h.1, h.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨label h.1, h.2⟩))
    · obtain ⟨⟨a, ha, hw⟩, hz⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨a, ha, label hw⟩, hz⟩)))
    all_goals omega
  · intro F h i j hij
    have hr := h j i hij
    rw [pm] at hr
    exact ⟨fun hh => hr.mp hh.symm, fun hh => (hr.mpr hh).symm⟩

theorem L2d_cycle {T : Cube} (h : Admissible {Q | Candidate 6 Q} T) :
    Admissible {Q | Candidate 6 Q} (fun i j k => T k i j) := by
  refine ⟨fun i j k => h.1 k i j, h.2.2.2.1, (L2d_flip h.2.1).1,
    (L2d_flip h.2.2.1).1, ?_⟩
  rintro ⟨p, h1, h2, h3⟩
  have y : Edge (xy T) (p 2) (p 3) := ⟨h2.1, by rw [add_comm]; exact h2.2⟩
  have z : Edge (xz T) (p 4) (p 5) := ⟨h3.1, by rw [add_comm]; exact h3.2⟩
  let f : C → C := ![2,3,4,5,0,1]
  have hin : Function.Injective f := by
    unfold Function.Injective f
    decide +kernel
  exact h.2.2.2.2 ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin)).trans p, y, z, h1⟩

theorem L2d_back {T : Cube} (h : Admissible {Q | Candidate 6 Q} T) :
    let W : Cube := fun i j k => T k i j
    ((PM (yz W) ↔ ¬ (PM (xy W) ↔ PM (xz W))) ∧
      ∃ F : Finset C, F.card = 3 ∧ Respects F (xy W) ∧ Respects F (xz W) ∧ Respects F (yz W)) →
    (PM (yz T) ↔ ¬ (PM (xy T) ↔ PM (xz T))) ∧
      ∃ F : Finset C, F.card = 3 ∧ Respects F (xy T) ∧ Respects F (xz T) ∧ Respects F (yz T) := by
  intro W hW
  obtain ⟨hp, F, hF, ha, hb, hd⟩ := hW
  obtain ⟨_, px, rx⟩ := L2d_flip h.2.1
  obtain ⟨_, py, ry⟩ := L2d_flip h.2.2.1
  refine ⟨?_, F, hF, rx F hb, ry F hd, ha⟩
  change PM (yz W) ↔ PM (xz T) at py
  change PM (xz W) ↔ PM (xy T) at px
  rw [py, px] at hp
  change PM (xz T) ↔ ¬ (PM (yz T) ↔ PM (xy T)) at hp
  tauto

theorem L2d {T : Cube} (h : Admissible {Q | Candidate 6 Q} T) :
    Joint (xy T) (xz T) (yz T) := by
  have first {W : Cube} (hw : Admissible {Q | Candidate 6 Q} W) (hm : PM (xy W)) :
      (PM (yz W) ↔ ¬ (PM (xy W) ↔ PM (xz W))) ∧
        ∃ F : Finset C, F.card = 3 ∧ Respects F (xy W) ∧ Respects F (xz W) ∧ Respects F (yz W) := by
    obtain ⟨a, ha, g, hg⟩ := ((L2c hw.2.1).1.resolve_right (fun hn => hn.1 hm)).2
    have ha' : a ∈ ([656,920,1880,1884,2012,4060,5905] : List ℕ) :=
      List.mem_append_left [5905] ha
    have hn : a ≠ 5905 := by rintro rfl; simp at ha
    obtain ⟨p, cut, _⟩ := (L2d_core hw a ha' g hg (by simp [hm, hn])).1 hn
    exact ⟨by simp [hm, p], cut⟩
  have step (hx : PM (xy T) ∨ PM (xz T) ∨ PM (yz T)) :
      (PM (yz T) ↔ ¬ (PM (xy T) ↔ PM (xz T))) ∧
        ∃ F : Finset C, F.card = 3 ∧ Respects F (xy T) ∧ Respects F (xz T) ∧ Respects F (yz T) := by
    rcases hx with hp|hq|hr
    · exact first h hp
    · exact L2d_back h (L2d_back (L2d_cycle h)
        (first (L2d_cycle (L2d_cycle h)) ((L2d_flip h.2.2.1).2.1.mpr hq)))
    · exact L2d_back h (first (L2d_cycle h) hr)
  refine ⟨?_, fun hx => (step hx).2, ?_, ?_⟩
  · by_cases hx : PM (xy T) ∨ PM (xz T) ∨ PM (yz T)
    · exact (step hx).1
    tauto
  · intro hp hq
    have hm := L2d_marked hp
    obtain ⟨g, hg⟩ := hp
    exact ((L2d_core h 656 (by decide) g hg (by simp [hm])).1 (by decide)).2.2 rfl hq
  rintro ⟨g, hg⟩ hq hr
  have small {P : PairTable} (hs : Small P) : ¬ PM P := by
    apply insideNotPM
    rcases hs with h0|h3|h53
    · exact ⟨0, by decide, h0⟩
    · exact ⟨36, by decide, h3⟩
    · exact ⟨5905, by decide, h53⟩
  have hn := small (P := xy T) (Or.inr (Or.inr ⟨g, hg⟩))
  exact ((L2d_core h 5905 (by decide) g hg (by simp [hn])).2 rfl (small hq) (small hr)).1 hq hr

theorem L2e_two {x y : C} (hne : x ≠ y) {f : C → ℝ} (hf : ∀ i, 0 ≤ f i) :
    f x + f y ≤ ∑ i, f i := by
  calc
    _ = ∑ i ∈ ({x,y} : Finset C), f i := by simp [hne]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => hf _)

-- Two distinct rows can send off-diagonal mass to just one column.
-- The column has capacity one, so their diagonal contributions sum to at least one.
theorem L2e_trace {P : PairTable} (hp : Doubly P) (hi : Inside P)
    (hn : ¬ Shape P 5905) : 1 ≤ ∑ i, P i i := by
  have leaves :
      ∀ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905] : List ℕ), a ≠ 5905 →
        ∃ x y z : C, x ≠ y ∧ (∀ i, marked a x i = true → i = z) ∧
          (∀ i, marked a y i = true → i = z) := by decide +kernel
  obtain ⟨a, ha, g, hg⟩ := hi
  have ne : a ≠ 5905 := by
    rintro rfl
    exact hn ⟨g, hg⟩
  obtain ⟨x, y, z, hxy, hx, hy⟩ := leaves a ha ne
  have row (i : C) (h : ∀ j, marked a i j = true → j = z) :
      1 ≤ P (g i) (g i) + P (g i) (g z) := by
    rw [← hp.2.1 (g i)]
    calc
      _ ≤ ∑ j, ((if j = g i then P (g i) (g i) else 0) +
          (if j = g z then P (g i) (g z) else 0)) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = g i
        · subst j
          rw [if_pos rfl]
          split <;> linarith [hp.1 (g i) (g z)]
        rw [if_neg hj, zero_add]
        split
        · subst j
          exact le_rfl
        rename_i hjz
        by_contra! hh
        obtain ⟨k, rfl⟩ := g.surjective j
        have he : Edge P (g i) (g k) :=
          ⟨Ne.symm hj, add_pos_of_pos_of_nonneg hh (hp.1 _ _)⟩
        exact hjz (congrArg g (h k ((L2d_edge hg _ _).mp he)))
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have col := L2e_two (g.injective.ne hxy) (f := fun i => P i (g z)) (fun i => hp.1 _ _)
  rw [hp.2.2] at col
  have diag := L2e_two (g.injective.ne hxy) (f := fun i => P i i) (fun i => hp.1 _ _)
  linarith only [diag, col, row x hx, row y hy]

theorem L2e {P : PairTable} {m : Mix} (hp : Candidate 6 P) (hn : ¬ PM P)
    (h : Fits {Q | Candidate 6 Q ∧ ¬ PM Q} P m) :
    ¬ Shape P 5905 ∧ 1 ≤ ∑ i, P i i := by
  have hi : Inside P := ((L2c hp).1.resolve_left (fun h => hn h.1)).2
  suffices hh : ¬ Shape P 5905 from ⟨hh, L2e_trace hp.1 hi hh⟩
  rintro ⟨g, hg⟩
  have edge : Edge P (g 0) (g 1) := (hg _ _ (by decide)).mpr (by decide)
  have miss : ¬ Edge P (g 0) (g 2) := by rw [hg _ _ (by decide)]; decide
  have miss' : ¬ Edge P (g 1) (g 2) := by rw [hg _ _ (by decide)]; decide
  -- The bridge implication forces the chosen third-colour cell to vanish
  -- in every positive slot. The mixture equation then kills the first cell.
  have vanish (i j k : C) (hij : Edge P i j) (hik : ¬ Edge P i k)
      (hne : i ≠ k) (hne' : j ≠ k) : P i j = 0 := by
    have eq := h.2.2.2 i j k
    have z : ∑ l, m.w l * m.t l i j k = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      by_cases hw : 0 < m.w l
      · obtain ⟨ht, heq⟩ := h.2.2.1 l hw
        have ht' := admissibleMono ht
          (show {Q | Candidate 6 Q ∧ ¬ PM Q} ⊆ {Q | Candidate 6 Q} from fun _ hQ => hQ.1)
        have no : ¬ PM (xy (m.t l)) := heq.symm ▸ hn
        have hg' : ∀ u v : C, u < v →
            (Edge (xy (m.t l)) (g u) (g v) ↔ Nat.testBit 5905 (bitIndex u v) = true) := by
          rw [heq]
          exact hg
        have hb := ((L2d_core ht' 5905 (by decide) g hg' (by simp [no])).2 rfl
          ht.2.2.1.2 ht.2.2.2.1.2).2
        rw [heq] at hb
        suffices hz : m.t l i j k = 0 by rw [hz, mul_zero]
        have nn := ht.1 i j k
        by_contra hnot
        have pos : 0 < m.t l i j k := lt_of_le_of_ne nn (Ne.symm hnot)
        have xzpos : 0 < xz (m.t l) i k := Finset.sum_pos' (fun u _ => ht.1 i u k)
          ⟨j, Finset.mem_univ j, pos⟩
        have yzpos : 0 < yz (m.t l) j k := Finset.sum_pos' (fun u _ => ht.1 u j k)
          ⟨i, Finset.mem_univ i, pos⟩
        have nnq : Doubly (xz (m.t l)) := ht.2.2.1.1.1
        have nnr : Doubly (yz (m.t l)) := ht.2.2.2.1.1.1
        exact hik (hb i j k hij ⟨hne, add_pos_of_pos_of_nonneg xzpos (nnq.1 _ _)⟩
          ⟨hne', add_pos_of_pos_of_nonneg yzpos (nnr.1 _ _)⟩)
      · rw [le_antisymm (le_of_not_gt hw) (h.1 _), zero_mul]
    linarith only [z, eq]
  have h01 := vanish _ _ _ edge miss (g.injective.ne (by decide)) (g.injective.ne (by decide))
  have rev : Edge P (g 1) (g 0) := ⟨edge.1.symm, by rw [add_comm]; exact edge.2⟩
  have h10 := vanish _ _ _ rev miss' (g.injective.ne (by decide)) (g.injective.ne (by decide))
  linarith only [edge.2, h01, h10]

-- L2. The finite lemma F, assembled from the bounded checks.
theorem L2 {S : Set PairTable} (h : Model S) : Law S := by
  classical
  have ds : S ⊆ {Q | Doubly Q} := fun Q hQ => h.doubly Q hQ
  have init : S ⊆ {Q | Candidate 0 Q} := by
    intro P hp
    obtain ⟨m, hm⟩ := h.mix P hp
    rcases (L2a (ds hp) (fitsMono hm ds)).1 with good | five
    · exact good
    have force := h.capture P hp fivePerms (fun u hu =>
      ((L2a (ds hp) (fitsMono hu ds)).2 five).2)
    obtain ⟨p, h5, hp', u, hu, l, hl, hid⟩ := force
    have f5 : Shape (pmatrix p) 684 := (Finset.mem_filter.mp h5).2
    exact False.elim (((L2a (ds hp') (fitsMono hu ds)).2 f5).1 l hl hid)
  have every (j : ℕ) (hj : j ≤ 6) : S ⊆ {Q | Candidate j Q} := by
    induction j with
    | zero => exact init
    | succ j ih =>
      have prev := ih (by omega)
      intro P hp
      obtain ⟨m, hm⟩ := h.mix P hp
      exact L2b (by omega : j < 6) (prev hp) (fitsMono hm prev)
  have finalList := every 6 le_rfl
  refine ⟨fun P hp => (L2c (finalList hp)).1, fun P hp => (L2c (finalList hp)).2,
    fun T ht => L2d (admissibleMono ht finalList), ?_⟩
  intro hn P hp
  obtain ⟨m, hm⟩ := h.mix P hp
  exact L2e (finalList hp) (hn P hp) (fitsMono hm (fun Q hQ => ⟨finalList hQ, hn Q hQ⟩))

variable {c : Paint n} {e k : ℝ} {S : Set PairTable} {s : Fin n → Bool}
  {H : Graphs n} {B : Finset C}

theorem inj6 {a b d p q r : C}
    (ab : a ≠ b) (ad : a ≠ d) (ap : a ≠ p) (aq : a ≠ q) (ar : a ≠ r)
    (bd : b ≠ d) (bp : b ≠ p) (bq : b ≠ q) (br : b ≠ r)
    (dp : d ≠ p) (dq : d ≠ q) (dr : d ≠ r)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    Function.Injective ![a,b,d,p,q,r] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

theorem heavyPermutation {P : PairTable} (h : Doubly P) :
    ∃ f : C → C, Function.Injective f ∧ ∀ i, 1 / 800 < P i (f i) := by
  classical
  let nb (i : C) := Finset.univ.filter fun j => 1 / 800 < P i j
  have hall (A : Finset C) : A.card ≤ (A.biUnion nb).card := by
    let U := A.biUnion nb
    have cols (j : C) : ∑ i ∈ A, P i j ≤ (if j ∈ U then 1 else 0) + 6 / 800 := by
      by_cases hj : j ∈ U
      · rw [if_pos hj]
        have hle : ∑ i ∈ A, P i j ≤ ∑ i, P i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
            (fun i _ _ => h.1 i j)
        linarith [h.2.2 j]
      · rw [if_neg hj, zero_add]
        have small (i : C) (hi : i ∈ A) : P i j ≤ 1 / 800 := by
          by_contra! hx
          exact hj (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        have size : A.card ≤ 6 := by simpa [C] using Finset.card_le_univ A
        have hsize : (A.card : ℝ) ≤ 6 := by exact_mod_cast size
        calc
          _ ≤ ∑ _ ∈ A, (1 / 800 : ℝ) := Finset.sum_le_sum small
          _ ≤ 6 / 800 := by rw [Finset.sum_const, nsmul_eq_mul]; linarith
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => cols j
    rw [Finset.sum_comm, Finset.sum_add_distrib] at hh
    have bound : (A.card : ℝ) ≤ U.card + (6 : ℝ) * (6 / 800) := by
      simpa [h.2.1, C] using hh
    by_contra! hn
    have hn' : (U.card : ℝ) + 1 ≤ A.card := by exact_mod_cast (Nat.succ_le_of_lt hn)
    linarith
  obtain ⟨f, hf, ha⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nb).mp hall
  exact ⟨f, hf, fun i => (Finset.mem_filter.mp (ha i)).2⟩

theorem L3a (hm : Model S) (hf : Law S) :
    ∀ P ∈ S, PM P → Hits (1 / 800) P := by
  intro P hp hpm
  obtain ⟨B, hB, hres⟩ := (hf.split P hp hpm).2
  obtain ⟨f, hf', ha⟩ := heavyPermutation (hm.doubly P hp)
  let v : Fin 3 ≃ ↥B := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
  let u : Fin 3 → C := fun i => (v i).val
  have inj : Function.Injective u := fun _ _ h => v.injective (Subtype.ext h)
  have sep (i j : Fin 3) : u i ≠ f (u j) := by
    intro heq
    have hpos : 0 < P (u j) (f (u j)) := lt_trans (by norm_num) (ha _)
    have hmem : f (u j) ∈ B := heq ▸ (show u i ∈ B from (v i).property)
    exact (hres _ _ hpos).mp (iff_of_true (v j).property hmem) hpm
  have strong (i : C) : 1 / 800 < P i (f i) + P (f i) i :=
    lt_add_of_lt_of_nonneg (ha i) ((hm.doubly P hp).1 _ _)
  let l : C → C := ![u 0, f (u 0), u 1, f (u 1), u 2, f (u 2)]
  have hin : Function.Injective l :=
    inj6 (sep _ _) (inj.ne (by decide)) (sep _ _) (inj.ne (by decide)) (sep _ _)
      (sep _ _).symm (hf'.ne (inj.ne (by decide))) (sep _ _).symm (hf'.ne (inj.ne (by decide)))
      (sep _ _) (inj.ne (by decide)) (sep _ _) (sep _ _).symm
      (hf'.ne (inj.ne (by decide))) (sep _ _)
  exact ⟨Equiv.ofBijective l (Finite.injective_iff_bijective.mp hin),
    strong (u 0), strong (u 1), strong (u 2)⟩

theorem hitsTransfer {P Q : PairTable} {a b : ℝ} (h : Close e P Q)
    (hle : b + 2 * e ≤ a) (hp : Hits a P) : Hits b Q := by
  have step (i j : C) (hij : a < P i j + P j i) : b < Q i j + Q j i := by
    linarith [(abs_le.mp (h i j)).2, (abs_le.mp (h j i)).2]
  obtain ⟨p, h1, h2, h3⟩ := hp
  exact ⟨p, step _ _ h1, step _ _ h2, step _ _ h3⟩

theorem L3 (he : Tiny e) (hm : Model S) (hf : Law S) :
    (∀ P ∈ S, PM P → Hits (1 / 800) P) ∧ Aligned c S e := by
  have h := L3a hm hf
  refine ⟨h, ?_⟩
  intro x y hxy P hp hcl
  constructor
  · intro ho
    exact hitsTransfer (b := 0) hcl (by linarith [he.2]) ho.2
  · intro hpm
    have hrev : Close e P (tab c x y) := by
      intro i j
      rw [abs_sub_comm]
      exact hcl i j
    exact ⟨hxy, hitsTransfer hrev (by linarith [he.2]) (h P hp hpm)⟩

-- Count the diagonal as well, with no restriction on its colour.
theorem L4_count (hr : n % 6 = 1) (hb : Balanced c) (x : Fin n) (i : C) :
    |6 * ((Finset.univ.filter fun t => c s(x,t) = i).card : ℝ) - n| ≤ 6 := by
  let J := Finset.univ.filter fun t => c s(x,t) = i
  let A := Finset.univ.filter fun t => t ≠ x ∧ c s(x,t) = i
  have ha : A.card = n / 6 := hb x i
  have hl : A.card ≤ J.card := by
    apply Finset.card_le_card
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
  have hu : J.card ≤ A.card + 1 := by
    apply le_trans _ (Finset.card_insert_le x A)
    apply Finset.card_le_card
    intro t ht
    by_cases h : t = x
    · exact Finset.mem_insert.mpr (Or.inl h)
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp ht).2⟩))
  have a : (n : ℝ) ≤ 6 * J.card + 6 := by exact_mod_cast (show n ≤ 6 * J.card + 6 by omega)
  have b : 6 * (J.card : ℝ) ≤ n + 6 := by exact_mod_cast (show 6 * J.card ≤ n + 6 by omega)
  change |6 * (J.card : ℝ) - n| ≤ 6
  rw [abs_le]
  constructor <;> linarith

theorem L4_col (hr : n % 6 = 1) (hb : Balanced c) (t : Fin n) (i : C) :
    |6 * (∑ y, if c s(y,t) = i then (1 : ℝ) else 0) - n| ≤ 6 := by
  have swap (y : Fin n) : s(y,t) = s(t,y) := Sym2.eq_swap
  simp_rw [swap]
  rw [Finset.sum_boole]
  exact L4_count hr hb t i

theorem L4_cell (hn : 0 < n) {x y : Fin n} {i j : C}
    (h : tab c x y i j ≤ e) :
    (∑ t ∈ Finset.univ.filter (fun t => c s(x,t) = i),
      if c s(y,t) = j then (1 : ℝ) else 0) ≤ e * n / 6 := by
  rw [Finset.sum_boole, Finset.filter_filter]
  unfold tab at h
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  linarith only [(div_le_iff₀ hpos).mp h]

theorem L4_diag (c : Paint n) (y z : Fin n) :
    ∑ i, tab c y z i i =
      6 * (∑ t, if c s(z,t) = c s(y,t) then (1 : ℝ) else 0) / n := by
  have cell (i : C) : tab c y z i i =
      6 * (∑ t, if c s(y,t) = i ∧ c s(z,t) = i then (1 : ℝ) else 0) / n := by
    rw [Finset.sum_boole]
    rfl
  simp_rw [cell]
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
  have one (t : Fin n) :
      (∑ i, if c s(y,t) = i ∧ c s(z,t) = i then (1 : ℝ) else 0) =
        if c s(z,t) = c s(y,t) then 1 else 0 := by
    simp [ite_and]
  simp_rw [one]

theorem L4_floor (hn : 0 < n) (he : Tiny e) (ha : Near c e k S)
    (ht : ∀ P ∈ S, 1 ≤ ∑ i, P i i) (y z : Fin n) :
    (n : ℝ) - n / 100000000 ≤
      6 * (∑ t, if c s(z,t) = c s(y,t) then (1 : ℝ) else 0) := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases h : y = z
  · subst z
    simp
    linarith
  obtain ⟨P, hp, hcl, -⟩ := ha.pair y z h
  have low (i : C) : P i i - e ≤ tab c y z i i := by
    linarith only [(abs_le.mp (hcl i i)).1]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => low i
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, L4_diag] at hsum
  push_cast at hsum
  have bound := (le_div_iff₀ hpos).mp hsum
  linarith only [bound, mul_le_mul_of_nonneg_right (ht P hp) hpos.le,
    mul_le_mul_of_nonneg_right he.2 hpos.le, hpos]

theorem L4_upper (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (he : Tiny e) (ha : Near c e k S) (ht : ∀ P ∈ S, 1 ≤ ∑ i, P i i)
    (Y : Finset (Fin n)) (y : Fin n) :
    6 * (∑ z ∈ Y, ∑ t, if c s(z,t) = c s(y,t) then (1 : ℝ) else 0) ≤
      (Y.card : ℝ) * n + (n : ℝ) ^ 2 / 10000000 := by
  let W (z : Fin n) := ∑ t, if c s(z,t) = c s(y,t) then (1 : ℝ) else 0
  let b := (n : ℝ) - n / 100000000
  have upper : 6 * (∑ z, W z) ≤ (n : ℝ) * (n + 6) := by
    unfold W
    rw [Finset.sum_comm, Finset.mul_sum]
    have per (t : Fin n) :
        6 * (∑ z, if c s(z,t) = c s(y,t) then (1 : ℝ) else 0) ≤ (n : ℝ) + 6 := by
      linarith only [(abs_le.mp (L4_col hr hb t (c s(y,t)))).2]
    apply le_trans (Finset.sum_le_sum fun t _ => per t)
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, le_refl]
  have nonneg (z : Fin n) : 0 ≤ 6 * W z - b :=
    sub_nonneg.mpr (L4_floor (by omega) he ha ht y z)
  have sub : ∑ z ∈ Y, (6 * W z - b) ≤ ∑ z, (6 * W z - b) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => nonneg z)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin] at sub
  have hn' : 10000000000 ≤ (n : ℝ) := by exact_mod_cast hn
  change 6 * (∑ z ∈ Y, W z) ≤ _
  unfold b at sub
  linarith only [sub, upper, mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg n),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) Y.card) (Nat.cast_nonneg n), sq_nonneg (n : ℝ)]

-- A missing undirected edge gives at least one small directed entry.
theorem L4_large (hn : 10000000000 ≤ n) (ha : Near c e k S)
    (hi : ∀ P ∈ S, Inside P) (x : Fin n) :
    ∃ (i j : C) (Y : Finset (Fin n)), n ≤ 40 * Y.card ∧ ∀ y ∈ Y, tab c x y i j ≤ e := by
  classical
  let E (p : C × C) := Finset.univ.filter fun y => tab c x y p.1 p.2 ≤ e
  have sub : Finset.univ.erase x ⊆ Finset.univ.biUnion E := by
    intro y hy
    obtain ⟨P, hp, hcl, -⟩ := ha.pair x y (Finset.mem_erase.mp hy).1.symm
    obtain ⟨i, j, hij, hmiss⟩ := missing (hi P hp)
    have hsum : P i j + P j i ≤ 0 := le_of_not_gt fun h => hmiss ⟨hij, h⟩
    have either : tab c x y i j ≤ e ∨ tab c x y j i ≤ e := by
      by_contra! h
      linarith only [hsum, h.1, h.2, (abs_le.mp (hcl i j)).2, (abs_le.mp (hcl j i)).2]
    rcases either with h | h
    · exact Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(j,i), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have big : ∃ p, n ≤ 40 * (E p).card := by
    by_contra! h
    have size := (Finset.card_le_card sub).trans Finset.card_biUnion_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin] at size
    have small : 40 * (∑ p, (E p).card) ≤ 36 * n := by
      rw [Finset.mul_sum]
      apply le_trans (Finset.sum_le_sum fun p _ => (h p).le)
      simp [C]
    omega
  obtain ⟨p, hp⟩ := big
  exact ⟨p.1, p.2, E p, hp, fun y hy => (Finset.mem_filter.mp hy).2⟩

theorem L4_variance (w : C → ℝ) (M : ℝ) (hw : ∑ a, w a = M) (j : C) :
    0 ≤ 6 * (∑ a, w a ^ 2) - M ^ 2 ∧
    M ^ 2 / 6 - 2 * M * w j ≤ 6 * (∑ a, w a ^ 2) - M ^ 2 := by
  have dev (a : C) : (w a - M / 6) ^ 2 =
      w a ^ 2 - (M / 3) * w a + M ^ 2 / 36 := by ring
  have h : (w j - M / 6) ^ 2 ≤ ∑ a, (w a - M / 6) ^ 2 :=
    Finset.single_le_sum (f := fun a => (w a - M / 6) ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ _)
  simp only [dev, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h
  push_cast at h
  constructor <;> linarith only [h, sq_nonneg (w j - M / 6), sq_nonneg (w j)]

theorem L4_energy (f : Fin n → C) (Y : Finset (Fin n)) :
    (∑ y ∈ Y, ∑ z ∈ Y, if f z = f y then (1 : ℝ) else 0) =
      ∑ a : C, (∑ z ∈ Y, if f z = a then (1 : ℝ) else 0) ^ 2 := by
  let w (a : C) := ∑ z ∈ Y, if f z = a then (1 : ℝ) else 0
  have cell (a : C) : w a ^ 2 = ∑ y ∈ Y, if f y = a then w a else 0 := by
    rw [pow_two]
    unfold w
    rw [Finset.sum_mul]
    simp only [ite_mul, one_mul, zero_mul]
  change (∑ y ∈ Y, w (f y)) = ∑ a, w a ^ 2
  simp_rw [cell]
  rw [Finset.sum_comm (s := (Finset.univ : Finset C)) (t := Y)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_pos]

theorem L4_gap {N M L W : ℝ} (he : Tiny e) (hn : 0 < N)
    (hm : N ≤ 40 * M) (hl : N ≤ 7 * L) (hw : W ≤ M * (e * N / 6))
    (hd : L * (M ^ 2 / 6) - 2 * M * W ≤ M * (N ^ 2 / 10000000)) : False := by
  have hm' : 0 < M := by linarith
  have cut := mul_le_mul_of_nonneg_right hl (sq_nonneg M)
  have mass := mul_le_mul_of_nonneg_right hm (mul_nonneg hm'.le hn.le)
  have err := mul_le_mul_of_nonneg_right he.2 (mul_nonneg (sq_nonneg M) hn.le)
  have loss := mul_le_mul_of_nonneg_left hw hm'.le
  have pos := mul_pos hm' (mul_pos hn hn)
  linarith only [cut, mass, err, loss, pos, hd]

theorem L4 (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (he : Tiny e) (ha : Near c e k S) (hf : Law S)
    (hg : ∀ P ∈ S, PM P → Hits (1 / 800) P) :
    ∃ x y, Opp c x y := by
  classical
  by_contra hnone
  have habs := ha.absent fun x y h => hnone ⟨x, y, h⟩
  have hnp (P : PairTable) (hp : P ∈ S) : ¬ PM P :=
    fun h => habs P hp (hg P hp h)
  have hi (P : PairTable) (hp : P ∈ S) : Inside P := by
    rcases hf.shapes P hp with h | h
    · exact (hnp _ hp h.1).elim
    exact h.2
  have ht (P : PairTable) (hp : P ∈ S) : 1 ≤ ∑ i, P i i := (hf.trace hnp P hp).2
  let x : Fin n := ⟨0, by omega⟩
  obtain ⟨i, j, Y, hY, hsmall⟩ := L4_large hn ha hi x
  let J := Finset.univ.filter fun t => c s(x,t) = i
  let M : ℝ := Y.card
  let w (t : Fin n) (a : C) := ∑ y ∈ Y, if c s(y,t) = a then (1 : ℝ) else 0
  have hM : (n : ℝ) ≤ 40 * M := by unfold M; exact_mod_cast hY
  have hn' : 10000000000 ≤ (n : ℝ) := by exact_mod_cast hn
  have hJ : (n : ℝ) ≤ 7 * J.card := by
    have hc : |6 * (J.card : ℝ) - n| ≤ 6 := L4_count hr hb x i
    linarith only [hn', (abs_le.mp hc).1]
  have rare : ∑ t ∈ J, w t j ≤ M * (e * n / 6) := by
    unfold w
    rw [Finset.sum_comm]
    apply le_trans (Finset.sum_le_sum fun y hy => L4_cell (by omega) (hsmall y hy))
    rw [Finset.sum_const, nsmul_eq_mul]
  have hw (t : Fin n) : ∑ a, w t a = M := by
    unfold w M
    rw [Finset.sum_comm]
    simp
  let D (t : Fin n) := 6 * (∑ a, w t a ^ 2) - M ^ 2
  have sub : (J.card : ℝ) * (M ^ 2 / 6) - 2 * M * (∑ t ∈ J, w t j) ≤ ∑ t, D t := by
    calc
      _ = ∑ t ∈ J, (M ^ 2 / 6 - 2 * M * w t j) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ ∑ t ∈ J, D t := Finset.sum_le_sum fun t _ => (L4_variance _ _ (hw t) j).2
      _ ≤ ∑ t, D t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun t _ _ => (L4_variance _ _ (hw t) j).1)
  have total : (∑ y ∈ Y, ∑ z ∈ Y, ∑ t, if c s(z,t) = c s(y,t) then (1 : ℝ) else 0) =
      ∑ t, ∑ a, w t a ^ 2 := by
    simp_rw [Finset.sum_comm (s := Y) (t := Finset.univ)]
    exact Finset.sum_congr rfl fun t _ => L4_energy (fun z => c s(z,t)) Y
  have ub := Finset.sum_le_sum (s := Y) fun y _ => L4_upper hn hr hb he ha ht Y y
  rw [← Finset.mul_sum, total, Finset.sum_const, nsmul_eq_mul] at ub
  have bound : ∑ t, D t ≤ M * ((n : ℝ) ^ 2 / 10000000) := by
    unfold D
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
    unfold M
    linarith only [ub]
  exact L4_gap he (by linarith) hM hJ rare (sub.trans bound)

theorem L5 (ha : Near c e k S) (hf : Law S) (hl : Aligned c S e)
    (ho : ∃ x y, Opp c x y) : ∃ s, Both s ∧ Cut c s := by
  classical
  have swap (x y : Fin n) : Opp c x y → Opp c y x := by
    rintro ⟨hne, p, h1, h2, h3⟩
    have rev (i j : C) : tab c y x i j = tab c x y j i := by
      simp only [tab, and_comm]
    refine ⟨hne.symm, p, ?_, ?_, ?_⟩ <;> rw [rev, rev, add_comm] <;> assumption
  obtain ⟨x, y, hxy⟩ := ho
  let r : Fin n → Bool := fun z => decide (Opp c x z)
  have irr (z : Fin n) : ¬ Opp c z z := fun h => h.1 rfl
  refine ⟨r, ⟨x, y, ?_⟩, ?_⟩
  · simp [r, hxy, irr]
  intro u v
  by_cases h : u = v
  · subst v
    simp [irr]
  by_cases hu : x = u
  · subst u
    simp [r, irr]
  by_cases hv : x = v
  · subst v
    have huv : Opp c u x ↔ Opp c x u := ⟨swap _ _, swap _ _⟩
    simp [r, huv, irr]
  obtain ⟨T, hT, a, b, d⟩ := ha.tri x u v hu hv h
  have h1 := hl x u hu _ hT.2.1 a.1
  have h2 := hl x v hv _ hT.2.2.1 b.1
  have h3 := hl u v h _ hT.2.2.2.1 d.1
  rw [h3, (hf.joint _ hT).1, ← h1, ← h2]
  simp [r]

theorem L6_pos {A P : PairTable} (h : Close k A P) {i j : C} (hij : k < A i j) :
    0 < P i j := by
  linarith only [hij, (abs_le.mp (h i j)).2]

theorem L6_exclude (ha : Near c e k S) (hf : Law S) (hl : Aligned c S e)
    (hc : Cut c s) {x y z : Fin n} (hxy : s x ≠ s y) (hxz : s x = s z) (hne : x ≠ z)
    {i j : C} (hcross : k < tab c x y i j ∨ k < tab c x y j i)
    (hstay : k < tab c x z i j) : False := by
  have h₁ : x ≠ y := ne_of_apply_ne s hxy
  have h₂ : y ≠ z := by
    intro hyz
    exact hxy (hyz.symm ▸ hxz)
  obtain ⟨T, ht, a, b, -⟩ := ha.fine x y z h₁ hne h₂
  have hm : PM (xy T) := (hl x y h₁ _ ht.2.1
    (fun i j => (a i j).trans ha.scales.2)).mp ((hc x y).mpr hxy)
  have hn : ¬ PM (xz T) := by
    intro h
    exact (hc x z).mp ((hl x z hne _ ht.2.2.1
      (fun i j => (b i j).trans ha.scales.2)).mpr h) hxz
  obtain ⟨B, -, hp, hq, -⟩ := (hf.joint _ ht).2.1 (Or.inl hm)
  have same : i ∈ B ↔ j ∈ B := (hq i j (L6_pos b hstay)).mpr hn
  rcases hcross with h | h
  · exact (hp i j (L6_pos a h)).mp same hm
  exact (hp j i (L6_pos a h)).mp same.symm hm

theorem L6_graph (hn : 10000000000 ≤ n) (ha : Near c e k S) (hf : Law S)
    (hl : Aligned c S e) (hc : Cut c s) :
    ∃ H : Graphs n, (∀ x i, i ∉ H x i) ∧ (∀ x i j, j ∈ H x i ↔ i ∈ H x j) ∧
    ∀ x y, x ≠ y → ∀ i j, k < tab c x y i j → (j ∈ H x i ↔ s x ≠ s y) := by
  classical
  let H : Graphs n := fun x i => Finset.univ.filter fun j =>
    ∃ y, s x ≠ s y ∧ (k < tab c x y i j ∨ k < tab c x y j i)
  have mem (x : Fin n) (i j : C) :
      j ∈ H x i ↔ ∃ y, s x ≠ s y ∧ (k < tab c x y i j ∨ k < tab c x y j i) := by
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x i h
    obtain ⟨y, hy, hij⟩ := (mem _ _ _).mp h
    have hxy := ne_of_apply_ne s hy
    have size : 1 < (Finset.univ.erase x).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne size y
    obtain ⟨T, ht, a, -, -⟩ :=
      ha.fine x y z hxy (Finset.mem_erase.mp hz).1.symm hzy.symm
    have hm : PM (xy T) := (hl x y hxy _ ht.2.1
      (fun i j => (a i j).trans ha.scales.2)).mp ((hc x y).mpr hy)
    have hp := L6_pos a (hij.elim id id)
    rw [(hf.split _ ht.2.1 hm).1 i] at hp
    exact lt_irrefl _ hp
  · intro x i j
    rw [mem, mem]
    constructor <;> rintro ⟨y, hy, h⟩ <;> exact ⟨y, hy, h.symm⟩
  · intro x z hxz i j hij
    rw [mem]
    constructor
    · rintro ⟨y, hy, h⟩ hs
      exact L6_exclude ha hf hl hc hy hs hxz h hij
    exact fun h => ⟨z, h, Or.inl hij⟩

-- Within the columns carrying i at x, classify row y by the colour graph.
theorem L6_row (hn : 0 < n) (hk : 0 < k) (hs : ∀ x i, i ∉ H x i)
    (hu : ∀ x y, x ≠ y → ∀ i j, k < tab c x y i j → (j ∈ H x i ↔ s x ≠ s y))
    (x : Fin n) (i : C) (y : Fin n) :
    let J := Finset.univ.filter fun t => c s(x,t) = i
    |(∑ j ∈ H x i, ∑ t ∈ J, if c s(y,t) = j then (1 : ℝ) else 0) -
      (if s x ≠ s y then (J.card : ℝ) else 0)| ≤ k * n := by
  intro J
  let d (j : C) := ∑ t ∈ J, if c s(y,t) = j then (1 : ℝ) else 0
  have wrong (j : C) (h : ¬ (j ∈ H x i ↔ s x ≠ s y)) : d j ≤ k * n / 6 := by
    by_cases heq : x = y
    · subst y
      have hji : i ≠ j := by
        intro hij
        subst j
        exact h (by simp [hs])
      have hz : d j = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        rw [(Finset.mem_filter.mp ht).2, if_neg hji]
      rw [hz]
      positivity
    exact L4_cell hn (le_of_not_gt fun hbig => h (hu x y heq i j hbig))
  have small (D : Finset C) (hd : ∀ j ∈ D, ¬ (j ∈ H x i ↔ s x ≠ s y)) :
      0 ≤ ∑ j ∈ D, d j ∧ ∑ j ∈ D, d j ≤ k * n := by
    constructor
    · exact Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun t _ => by split <;> norm_num
    have size : D.card ≤ 6 := by simpa [C] using Finset.card_le_univ D
    have size' : (D.card : ℝ) ≤ 6 := by exact_mod_cast size
    apply le_trans (Finset.sum_le_sum fun j hj => wrong j (hd j hj))
    rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right size' (mul_nonneg hk.le (Nat.cast_nonneg n))]
  change |(∑ j ∈ H x i, d j) - _| ≤ _
  by_cases hy : s x ≠ s y
  · have all : ∑ j, d j = J.card := by
      unfold d
      rw [Finset.sum_comm]
      simp
    have part := (Finset.sum_add_sum_compl (H x i) d).trans all
    have err := small (H x i)ᶜ fun j hj h => (Finset.mem_compl.mp hj) (h.mpr hy)
    rw [if_pos hy, abs_le]
    constructor <;> linarith only [err.1, err.2, part]
  · have err := small (H x i) fun j hj h => hy (h.mp hj)
    rw [if_neg hy, abs_le]
    constructor <;> linarith only [err.1, err.2]

theorem L6_sum {α : Type} (A : Finset α) (u v : α → ℝ) (b : ℝ)
    (h : ∀ a, |u a - v a| ≤ b) :
    |(∑ a ∈ A, u a) - ∑ a ∈ A, v a| ≤ (A.card : ℝ) * b := by
  rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (Finset.sum_le_sum fun a _ => h a)
  simp

theorem L6_cols (hr : n % 6 = 1) (hb : Balanced c) (J : Finset (Fin n)) (D : Finset C) :
    |6 * (∑ y, ∑ j ∈ D, ∑ t ∈ J, if c s(y,t) = j then (1 : ℝ) else 0) -
      (D.card : ℝ) * (J.card * (n : ℝ))| ≤ 36 * (J.card : ℝ) := by
  let f (j : C) (y t : Fin n) : ℝ := if c s(y,t) = j then 1 else 0
  have per (j : C) :
      |6 * (∑ y, ∑ t ∈ J, f j y t) - (J.card : ℝ) * n| ≤ (J.card : ℝ) * 6 := by
    have h := L6_sum J (fun t => 6 * ∑ y, f j y t) (fun _ => (n : ℝ)) 6
      (fun t => L4_col hr hb t j)
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have h := L6_sum D (fun j => 6 * ∑ y, ∑ t ∈ J, f j y t)
    (fun _ => (J.card : ℝ) * n) _ per
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul] at h
  have hd : (D.card : ℝ) ≤ 6 := by
    exact_mod_cast (show D.card ≤ 6 by simpa [C] using Finset.card_le_univ D)
  apply le_trans h
  linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg J.card)]

theorem L6_degree (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (hk : Tiny k) (hs : ∀ x i, i ∉ H x i)
    (hu : ∀ x y, x ≠ y → ∀ i j, k < tab c x y i j → (j ∈ H x i ↔ s x ≠ s y))
    (x : Fin n) (i : C) :
    |6 * (otherSize s x : ℝ) - (H x i).card * (n : ℝ)| ≤ (n : ℝ) / 100 := by
  let J := Finset.univ.filter fun t => c s(x,t) = i
  let u (y : Fin n) := ∑ j ∈ H x i, ∑ t ∈ J, if c s(y,t) = j then (1 : ℝ) else 0
  let v (y : Fin n) : ℝ := if s x ≠ s y then J.card else 0
  have count : ∑ y, v y = (otherSize s x : ℝ) * J.card := by
    unfold v otherSize
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have row := L6_sum Finset.univ u v (k * n) (L6_row (by omega) hk.1 hs hu x i)
  rw [count, Finset.card_univ, Fintype.card_fin] at row
  have col : |6 * (∑ y, u y) - ((H x i).card : ℝ) * (J.card * (n : ℝ))| ≤
      36 * (J.card : ℝ) := L6_cols hr hb J (H x i)
  have hn' : 10000000000 ≤ (n : ℝ) := by exact_mod_cast hn
  have hc : |6 * (J.card : ℝ) - n| ≤ 6 := L4_count hr hb x i
  have hJ : (n : ℝ) ≤ 7 * J.card := by linarith only [hn', (abs_le.mp hc).1]
  have pos : 0 < (J.card : ℝ) := by linarith only [hn', hJ]
  have scale := mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg n)
  have small := mul_le_mul_of_nonneg_right hk.2 (sq_nonneg (n : ℝ))
  have big := mul_le_mul_of_nonneg_right hn' pos.le
  obtain ⟨r₁, r₂⟩ := abs_le.mp row
  obtain ⟨c₁, c₂⟩ := abs_le.mp col
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ pos <;>
    linarith only [r₁, r₂, c₁, c₂, small, big, scale, pos]

theorem L6 (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (he : Tiny e) (ha : Near c e k S) (hf : Law S) (hl : Aligned c S e)
    (hc : Cut c s) : ∃ H, Geometry c s k H := by
  obtain ⟨H, hs, hsym, hu⟩ := L6_graph hn ha hf hl hc
  refine ⟨H, hs, hsym, ?_, hu⟩
  intro x
  have hk : Tiny k := ⟨ha.scales.1, ha.scales.2.trans he.2⟩
  have deg := L6_degree hn hr hb hk hs hu x
  have le (i j : C) : (H x i).card ≤ (H x j).card := by
    by_contra! h
    have hgap : ((H x j).card : ℝ) + 1 ≤ (H x i).card := by
      exact_mod_cast (show (H x j).card + 1 ≤ (H x i).card by omega)
    have hn' : 10000000000 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hn', mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg n),
      (abs_le.mp (deg i)).1, (abs_le.mp (deg j)).2]
  refine ⟨(H x 0).card, ?_, deg 0⟩
  intro i
  have hi := le i 0
  have hj := le 0 i
  omega

def Rigid (c : Paint n) (s : Fin n → Bool) (e k : ℝ) (S : Set PairTable) : Prop :=
  ∀ y z, s y ≠ s z → ∀ P ∈ S, Approx e k (tab c y z) P → Shape P 656

theorem L7a_freq (hn : 10000000000 ≤ n) (hb : Balanced c) (x : Fin n) (i : C) :
    (n : ℝ) / 7 ≤ ∑ t, if c s(x,t) = i then (1 : ℝ) else 0 := by
  have sub : (Finset.univ.filter fun t => t ≠ x ∧ c s(x,t) = i) ⊆
      (Finset.univ.filter fun t => c s(x,t) = i) := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
  have h := Finset.card_le_card sub
  rw [hb x i] at h
  rw [Finset.sum_boole]
  have h' : n ≤ (Finset.univ.filter fun t => c s(x,t) = i).card * 7 := by omega
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 7)).mpr (by exact_mod_cast h')

theorem L7a_cell (hn : 10000000000 ≤ n) (x y : Fin n) (i j : C)
    (h : tab c x y i j ≤ 1 / 1000) :
    (∑ t, if c s(x,t) = i ∧ c s(y,t) = j then (1 : ℝ) else 0) ≤ (n : ℝ) / 6000 := by
  rw [Finset.sum_boole]
  unfold tab at h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  linarith only [(div_le_iff₀ hn').mp h]

theorem L7a_mass (hn : 10000000000 ≤ n) (hb : Balanced c) (x : Fin n)
    {i j : C} (hne : i ≠ j) : ∃ y, x ≠ y ∧ 1 / 1000 < tab c x y i j := by
  by_contra! h
  have allsmall (y : Fin n) : tab c x y i j ≤ 1 / 1000 := by
    by_cases heq : x = y
    · subst y
      have hem : (Finset.univ.filter fun t => c s(x,t) = i ∧ c s(x,t) = j) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact fun h => hne (h.1.symm.trans h.2)
      simp [tab, hem]
    exact h y heq
  have upper := Finset.sum_le_sum (s := Finset.univ)
    fun y _ => L7a_cell hn x y i j (allsmall y)
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at upper
  have lower (t : Fin n) :
      (if c s(x,t) = i then (1 : ℝ) else 0) * ((n : ℝ) / 7) ≤
      ∑ y, if c s(x,t) = i ∧ c s(y,t) = j then (1 : ℝ) else 0 := by
    by_cases ht : c s(x,t) = i
    · have eq (y : Fin n) : s(y,t) = s(t,y) := Sym2.eq_swap
      simp only [ht, true_and, if_true, one_mul]
      simpa only [eq] using L7a_freq hn hb t j
    simp [ht]
  have tot := Finset.sum_le_sum (s := Finset.univ) fun t _ => lower t
  rw [← Finset.sum_mul] at tot
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh := mul_le_mul_of_nonneg_right (L7a_freq hn hb x i)
    (by positivity : 0 ≤ (n : ℝ) / 7)
  linarith only [hh, tot, upper, mul_pos hpos hpos]

theorem L7a_degree (hn : 10000000000 ≤ n) (hd : Geometry c s k H)
    {x u : Fin n} (hx : 5 * otherSize s x ≤ 2 * n) (hxu : s x = s u) :
    ∃ d : ℕ, d ≤ 2 ∧ ∀ i, (H u i).card = d := by
  obtain ⟨d, hh, hr⟩ := hd.regular u
  have eq : otherSize s x = otherSize s u := by unfold otherSize; rw [hxu]
  rw [eq] at hx
  refine ⟨d, ?_, hh⟩
  by_contra! h
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
  have h1 : 5 * (otherSize s u : ℝ) ≤ 2 * n := by exact_mod_cast hx
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  linarith only [hpos, (abs_le.mp hr).1, h1, mul_le_mul_of_nonneg_right hd3 hpos.le]

theorem L7a_three {D : Finset C} {i j l : C} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : i ∈ D) (hj : j ∈ D) (hl : l ∈ D) : 3 ≤ D.card := by
  have sub : ({i,j,l} : Finset C) ⊆ D := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hi, hj, hl⟩
  have h := Finset.card_le_card sub
  rwa [Finset.card_eq_three.mpr ⟨i,j,l,hij,hil,hjl,rfl⟩] at h

-- Four vertices of a square would leave only two vertices for a second component.
theorem L7a_square {G : C → Finset C} {d : ℕ} (hdeg : ∀ i, (G i).card = d)
    (hle : d ≤ 2) (hir : ∀ i, i ∉ G i) (hsy : ∀ i j, j ∈ G i ↔ i ∈ G j)
    {a b i j : C} (hab : a ≠ b) (hij : i ≠ j)
    (hai : i ∈ G a) (haj : j ∈ G a) (hbi : i ∈ G b) (hbj : j ∈ G b) : False := by
  have diff {u v : C} (h : v ∈ G u) : u ≠ v := by
    rintro rfl
    exact hir _ h
  have fill {u v w : C} (hv : v ∈ G u) (hw : w ∈ G u) (hne : v ≠ w) :
      G u = {v,w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hw⟩
    rwa [hdeg, Finset.card_pair hne]
  have ga := fill hai haj hij
  have gb := fill hbi hbj hij
  have gi := fill ((hsy _ _).mp hai) ((hsy _ _).mp hbi) hab
  have gj := fill ((hsy _ _).mp haj) ((hsy _ _).mp hbj) hab
  have two : d = 2 := by rw [← hdeg a, ga, Finset.card_pair hij]
  let D : Finset C := {a,b,i,j}
  have size : Dᶜ.card = 2 := by
    have e1 : a ∉ ({b,i,j} : Finset C) := by simp [hab, diff hai, diff haj]
    have e2 : b ∉ ({i,j} : Finset C) := by simp [diff hbi, diff hbj]
    rw [Finset.card_compl, Fintype.card_fin]
    unfold D
    rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2,
      Finset.card_pair hij]
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < Dᶜ.card by omega)
  have hnt := Finset.mem_compl.mp ht
  simp only [D, Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
  have sub : G t ⊆ Dᶜ := by
    intro v hv
    have ht' := (hsy _ _).mp hv
    apply Finset.mem_compl.mpr
    intro hv'
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with h | h | h | h <;> subst v <;>
      simp [ga, gb, gi, gj, hnt.1, hnt.2.1, hnt.2.2.1, hnt.2.2.2] at ht'
  have htG := Finset.eq_of_subset_of_card_le sub (by rw [size, hdeg, two])
  apply hir t
  rwa [htG]

theorem L7a_pos {A P : PairTable} {r : ℝ} (h : Close r A P) {i j : C}
    (ha : r < A i j) : 0 < P i j := by
  linarith only [(abs_le.mp (h i j)).2, ha]

theorem L7a_chord (hn : 10000000000 ≤ n) (hb : Balanced c)
    (he : Tiny e) (ha : Near c e k S) (hf : Law S)
    (hl : Aligned c S e) (hc : Cut c s) (hd : Geometry c s k H)
    {u v : Fin n} (huv : s u ≠ s v) {a b i j : C} (haj : a ≠ j)
    (h1 : k < tab c u v a b ∨ k < tab c u v b a)
    (h2 : k < tab c u v b i ∨ k < tab c u v i b)
    (h3 : k < tab c u v i j ∨ k < tab c u v j i) : j ∈ H u a := by
  obtain ⟨z, huz, hz⟩ := L7a_mass hn hb u haj
  have hke : k ≤ e := ha.scales.2
  have hlarge : k < tab c u z a j := by linarith only [hz, he.2, hke]
  apply (hd.support u z huz _ _ hlarge).mpr
  intro hsame
  have huv' := ne_of_apply_ne s huv
  have hvz : v ≠ z := ne_of_apply_ne s (fun h => huv (hsame.trans h.symm))
  obtain ⟨T, ht, hp, hq, -⟩ := ha.fine u v z huv' huz hvz
  have weaken {A P : PairTable} (h : Close k A P) : Close e A P :=
    fun i j => (h i j).trans hke
  have pm := (hl u v huv' _ ht.2.1 (weaken hp)).mp ((hc u v).mpr huv)
  have nq : ¬ PM (xz T) := fun h =>
    (hc u z).mp ((hl u z huz _ ht.2.2.1 (weaken hq)).mpr h) hsame
  obtain ⟨D, -, rp, rq, -⟩ := (hf.joint T ht).2.1 (Or.inl pm)
  have diff {l m : C} (h : k < tab c u v l m ∨ k < tab c u v m l) :
      ¬ (l ∈ D ↔ m ∈ D) := by
    intro heq
    rcases h with h | h
    · exact (rp _ _ (L7a_pos hp h)).mp heq pm
    exact (rp _ _ (L7a_pos hp h)).mp heq.symm pm
  have same := (rq _ _ (L7a_pos hq hlarge)).mpr nq
  have d1 := diff h1
  have d2 := diff h2
  have d3 := diff h3
  tauto

theorem L7a_codes :
    ∀ m ∈ ([656,920,1880,1884,2012,4060] : List ℕ),
    m = 656 ∨ (m.testBit (bitIndex 0 4) = true ∧ m.testBit (bitIndex 0 5) = true ∧
      m.testBit (bitIndex 1 5) = true ∧
      (m.testBit (bitIndex 1 4) = true ∨ m.testBit (bitIndex 1 3) = true)) := by
  decide +kernel

theorem L7a (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (he : Tiny e) (ha : Near c e k S) (hf : Law S)
    (hl : Aligned c S e) (hc : Cut c s) (hd : Geometry c s k H)
    {x : Fin n} (hx : 5 * otherSize s x ≤ 2 * n) : Rigid c s e k S := by
  intro y z hyz P hp hap
  have pm := (hl y z (ne_of_apply_ne s hyz) P hp hap.1).mp ((hc y z).mpr hyz)
  have across : Across P := ((hf.shapes P hp).resolve_right (fun h => h.1 pm)).2
  obtain ⟨m, hm, p, shape⟩ := across
  rcases L7a_codes m hm with rfl | ⟨b04, b05, b15, cases'⟩
  · exact ⟨p, shape⟩
  have orient : ∃ u v, s x = s u ∧ s u ≠ s v ∧
      ∀ i j, 0 < P i j → k < tab c u v i j ∨ k < tab c u v j i := by
    by_cases h : s x = s y
    · exact ⟨y, z, h, hyz, fun i j hh => Or.inl (hap.2 i j hh)⟩
    have hxz : s x = s z := by
      cases ex : s x <;> cases ey : s y <;> cases ez : s z <;> simp_all
    refine ⟨z, y, hxz, hyz.symm, ?_⟩
    intro i j hij
    have rev : tab c z y j i = tab c y z i j := by simp only [tab, and_comm]
    exact Or.inr (rev.symm ▸ hap.2 _ _ hij)
  obtain ⟨u,v,hxu,huv,obs⟩ := orient
  obtain ⟨d,hle,hdeg⟩ := L7a_degree hn hd hx hxu
  have seen {i j : C} (hlt : i < j) (bit : m.testBit (bitIndex i j) = true) :
      k < tab c u v (p i) (p j) ∨ k < tab c u v (p j) (p i) := by
    have pos := ((shape i j hlt).mpr bit).2
    by_cases h : 0 < P (p i) (p j)
    · exact obs _ _ h
    exact (obs (p j) (p i) (by linarith only [pos, h])).symm
  have mem {i j : C} (h : k < tab c u v i j ∨ k < tab c u v j i) : j ∈ H u i := by
    rcases h with h | h
    · exact (hd.support u v (ne_of_apply_ne s huv) _ _ h).mpr huv
    exact (hd.symm u i j).mpr ((hd.support u v (ne_of_apply_ne s huv) _ _ h).mpr huv)
  have h04 := seen (i := 0) (j := 4) (by decide) b04
  have h05 := seen (i := 0) (j := 5) (by decide) b05
  have h15 := seen (i := 1) (j := 5) (by decide) b15
  exfalso
  rcases cases' with b14 | b13
  · have h14 := seen (i := 1) (j := 4) (by decide) b14
    exact L7a_square hdeg hle (hd.simple u) (hd.symm u) (p.injective.ne (by decide))
      (p.injective.ne (by decide)) (mem h04) (mem h05) (mem h14) (mem h15)
  have h13 := seen (i := 1) (j := 3) (by decide) b13
  have h03 := L7a_chord hn hb he ha hf hl hc hd huv
    (p.injective.ne (by decide)) h05 h15.symm h13
  have lo := L7a_three (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) h03 (mem h04) (mem h05)
  rw [hdeg] at lo
  omega

theorem L7b_mark {P : PairTable} {a : ℕ} {p : Perm}
    (hp : ∀ i j : C, i < j → (Edge P (p i) (p j) ↔ a.testBit (bitIndex i j) = true))
    (i j : C) : Edge P (p i) (p j) ↔ marked a i j = true := by
  rcases lt_trichotomy i j with h | h | h
  · simp [marked, h.ne, min_eq_left h.le, max_eq_right h.le, hp _ _ h]
  · subst j
    simp [marked, Edge]
  have rev : Edge P (p i) (p j) ↔ Edge P (p j) (p i) := by
    unfold Edge
    rw [add_comm]
    exact and_congr (not_congr eq_comm) Iff.rfl
  rw [rev, hp _ _ h]
  simp [marked, h.ne', min_eq_right h.le, max_eq_left h.le]

theorem L7b_size {P : PairTable} {a : ℕ} {p : Perm}
    (hp : ∀ i j : C, i < j → (Edge P (p i) (p j) ↔ a.testBit (bitIndex i j) = true))
    (i : C) [DecidablePred (Edge P (p i))] :
    (Finset.univ.filter (Edge P (p i))).card =
    (Finset.univ.filter fun j => marked a i j = true).card := by
  symm
  refine Finset.card_bij (fun j _ => p j) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (L7b_mark hp i j).mpr (Finset.mem_filter.mp hj).2⟩
  · intro j _ l _ h
    exact p.injective h
  intro j hj
  obtain ⟨l,rfl⟩ := p.surjective j
  exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (L7b_mark hp i l).mp (Finset.mem_filter.mp hj).2⟩, rfl⟩

theorem L7b_degrees :
    (∀ a ∈ ([0,36,5905] : List ℕ), ∀ i : C,
      (Finset.univ.filter fun j => marked a i j = true).card ≤ 2) ∧
    (∀ i : C, (Finset.univ.filter fun j => marked 5905 i j = true).card = 2) := by
  decide +kernel

theorem L7b_full {P Q : PairTable} (hp : Shape P 5905) (hq : Small Q)
    (h : ∀ i j, Edge P i j → Edge Q i j) :
    Shape Q 5905 ∧ ∀ i j, Edge Q i j → Edge P i j := by
  classical
  obtain ⟨p, shape⟩ := hp
  have sm : ∃ a ∈ ([0,36,5905] : List ℕ), Shape Q a := by
    rcases hq with hq | hq | hq
    · exact ⟨0, by decide, hq⟩
    · exact ⟨36, by decide, hq⟩
    exact ⟨5905, by decide, hq⟩
  obtain ⟨a,ha,q,shape'⟩ := sm
  have rev (i j : C) (hed : Edge Q i j) : Edge P i j := by
    have sub : Finset.univ.filter (Edge P i) ⊆ Finset.univ.filter (Edge Q i) := by
      intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h _ _ (Finset.mem_filter.mp hl).2⟩
    have lo : (Finset.univ.filter (Edge P i)).card = 2 := by
      obtain ⟨l,rfl⟩ := p.surjective i
      rw [L7b_size shape, L7b_degrees.2]
    have hi : (Finset.univ.filter (Edge Q i)).card ≤ 2 := by
      obtain ⟨l,rfl⟩ := q.surjective i
      rw [L7b_size shape']
      exact L7b_degrees.1 a ha l
    have eq := Finset.eq_of_subset_of_card_le sub (by rw [lo]; exact hi)
    have hj : j ∈ Finset.univ.filter (Edge Q i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hed⟩
    rw [← eq] at hj
    exact (Finset.mem_filter.mp hj).2
  exact ⟨⟨p, fun i j hij => (Iff.intro (rev _ _) (h _ _)).trans (shape i j hij)⟩, rev⟩

theorem L7b_four {r : ℝ} (hr : r ≤ e) (hm : Model S) (hf : Law S)
    (h8 : Rigid c s e k S) (h4 : OnFour c S r k) {w x y z : Fin n}
    (hw : s w ≠ s x) (hy : s x = s y) (hz : s x = s z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {P : PairTable}
    (hp : Shape P 5905) (obs : ∀ i j, 0 < P i j → r < tab c x y i j) :
    ∀ i j, i ≠ j → (r < tab c x y i j ∨ r < tab c x z i j) → Edge P i j := by
  have hwy : s w ≠ s y := fun h => hw (h.trans hy.symm)
  have hwz : s w ≠ s z := fun h => hw (h.trans hz.symm)
  have wx := ne_of_apply_ne s hw
  have wy := ne_of_apply_ne s hwy
  have wz := ne_of_apply_ne s hwz
  let v : Fin 4 → Fin n := ![w,x,y,z]
  have hinj : Function.Injective v := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v] <;> grind
  obtain ⟨D, appr, tri⟩ := h4 v hinj
  have joint (i j l : Fin 4) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
      Joint (D i j) (D i l) (D j l) := by
    obtain ⟨T, ht, h1, h2, h3⟩ := tri i j l hij hil hjl
    rw [← h1, ← h2, ← h3]
    exact hf.joint T ht
  have cross (i : Fin 4) (hi : 0 ≠ i) (hwi : s w ≠ s (v i)) : Shape (D 0 i) 656 := by
    obtain ⟨mem, close, above⟩ := appr 0 i hi
    exact h8 w (v i) hwi _ mem ⟨fun a b => (close a b).trans hr, above⟩
  have a := cross 1 (by decide) hw
  have b := cross 2 (by decide) hwy
  have d := cross 3 (by decide) hwz
  have small (i j : Fin 4) (hi : 0 ≠ i) (hj : 0 ≠ j) (hij : i ≠ j) :=
    (joint 0 i j hi hj hij).2.2.1
  have sm12 := small 1 2 (by decide) (by decide) (by decide) a b
  have sm13 := small 1 3 (by decide) (by decide) (by decide) a d
  have sm23 := small 2 3 (by decide) (by decide) (by decide) b d
  have positive (i j : Fin 4) (hne : i ≠ j) (l m : C) (hlm : l ≠ m)
      (h : r < tab c (v i) (v j) l m) : Edge (D i j) l m :=
    ⟨hlm, add_pos_of_pos_of_nonneg (L7a_pos (appr i j hne).2.1 h)
      ((hm.doubly _ (appr i j hne).1).1 _ _)⟩
  have sub (l m : C) (h : Edge P l m) : Edge (D 1 2) l m := by
    by_cases h1 : 0 < P l m
    · exact positive 1 2 (by decide) l m h.1 (obs _ _ h1)
    have h2 := positive 1 2 (by decide) m l h.1.symm (obs _ _ (by linarith only [h.2,h1]))
    exact ⟨h.1, by rw [add_comm]; exact h2.2⟩
  obtain ⟨sh, back⟩ := L7b_full hp sm12 sub
  intro i j hij seen
  apply back
  rcases seen with seen | seen
  · exact positive 1 2 (by decide) i j hij seen
  exact (joint 1 2 3 (by decide) (by decide) (by decide)).2.2.2 sh sm13 sm23 i j
    (Or.inl (positive 1 3 (by decide) i j hij seen))

theorem L7b_exclude (hn : 10000000000 ≤ n) (hb : Balanced c)
    (he : Tiny e) (hm : Model S) (hf : Law S) (hd : Geometry c s k H)
    {r : ℝ} (hkr : k ≤ r) (hr : r ≤ e) (h8 : Rigid c s e k S) (h4 : OnFour c S r k)
    {w x y : Fin n} (hw : s w ≠ s x) (hy : s x = s y) (hxy : x ≠ y)
    (hx : 5 * otherSize s x ≤ 2 * n) {P : PairTable}
    (obs : ∀ i j, 0 < P i j → r < tab c x y i j) : ¬ Shape P 5905 := by
  intro hp
  have third : ∃ z, x ≠ z ∧ y ≠ z ∧ s x = s z := by
    let U := Finset.univ.filter fun t => s x = s t
    have sum : U.card + otherSize s x = n := by
      unfold U otherSize
      rw [Finset.card_filter_add_card_filter_not]
      simp
    have large : 1 < (U.erase x).card := by
      rw [Finset.card_erase_of_mem (by simp [U])]
      omega
    obtain ⟨z,hz,hzy⟩ := Finset.exists_mem_ne large y
    obtain ⟨hzx,hU⟩ := Finset.mem_erase.mp hz
    exact ⟨z,hzx.symm,hzy.symm,(Finset.mem_filter.mp hU).2⟩
  have force (i j : C) (hne : i ≠ j) (miss : ¬ Edge P i j) : j ∈ H x i := by
    obtain ⟨z,hxz,heavy⟩ := L7a_mass hn hb x hne
    have above : r < tab c x z i j := by linarith only [hr, he.2, heavy]
    have large := lt_of_le_of_lt hkr above
    apply (hd.support x z hxz i j large).mpr
    intro hz
    apply miss
    by_cases hyz : y = z
    · subst z
      obtain ⟨u,hxu,hyu,hu⟩ := third
      exact L7b_four hr hm hf h8 h4 hw hy hu hxy hxu hyu hp obs i j hne (Or.inl above)
    exact L7b_four hr hm hf h8 h4 hw hy hz hxy hxz hyz hp obs i j hne (Or.inr above)
  obtain ⟨p,shape⟩ := hp
  have edge (j : C) (hlt : 0 < j) (bit : marked 5905 0 j ≠ true) : p j ∈ H x (p 0) :=
    force _ _ (p.injective.ne hlt.ne) (fun h => bit ((L7b_mark shape 0 j).mp h))
  have big := L7a_three (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (edge 2 (by decide) (by decide))
    (edge 3 (by decide) (by decide)) (edge 4 (by decide) (by decide))
  obtain ⟨d,hle,hdeg⟩ := L7a_degree hn hd hx (u := x) rfl
  rw [hdeg] at big
  omega

theorem L7b_diagonal {P : PairTable} (hd : Doubly P) (h : Shape P 0 ∨ Shape P 36)
    {x y : Fin n} (he : Tiny e) (hc : Close e (tab c x y) P) :
    19 / 10 ≤ ∑ i, tab c x y i i := by
  have shapes : ∃ a ∈ ([0,36] : List ℕ), Shape P a := by
    rcases h with h | h
    · exact ⟨0,by decide,h⟩
    exact ⟨36,by decide,h⟩
  obtain ⟨a,ha,p,shape⟩ := shapes
  have iso : ∀ m ∈ ([0,36] : List ℕ), ∀ i ∈ ([4,5] : List C),
      ∀ j : C, marked m i j ≠ true := by decide +kernel
  have big (i : C) (hi : i ∈ ([4,5] : List C)) :
      1 - e ≤ tab c x y (p i) (p i) := by
    have off (j : C) (_ : j ∈ Finset.univ) (hne : j ≠ p i) : P (p i) j = 0 := by
      apply le_antisymm _ (hd.1 _ _)
      by_contra! hpos
      obtain ⟨l,rfl⟩ := p.surjective j
      exact iso a ha i hi l ((L7b_mark shape i l).mp
        ⟨hne.symm, add_pos_of_pos_of_nonneg hpos (hd.1 _ _)⟩)
    have eq := hd.2.1 (p i)
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ (p i)) off] at eq
    linarith only [eq, (abs_le.mp (hc (p i) (p i))).1]
  have low : ∑ i ∈ ({p 4,p 5} : Finset C), tab c x y i i ≤ ∑ i, tab c x y i i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => by unfold tab; positivity)
  rw [Finset.sum_pair (p.injective.ne (by decide))] at low
  linarith only [he.2, low, big 4 (by decide), big 5 (by decide)]

theorem L7b (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (he : Tiny e) (ha : Near c e k S) (hm : Model S) (hf : Law S)
    (hl : Aligned c S e) (hs : Both s) (hc : Cut c s) (hd : Geometry c s k H)
    {x : Fin n} (hx : 5 * otherSize s x ≤ 2 * n) (h8 : Rigid c s e k S) :
    ∀ y, y ≠ x → s x = s y → 19 / 10 ≤ ∑ i, tab c x y i i := by
  intro y hyx hy
  obtain ⟨a,b,hab⟩ := hs
  have opp : ∃ w, s w ≠ s x := by
    by_cases h : s a = s x
    · exact ⟨b, fun h' => hab (h.trans h'.symm)⟩
    exact ⟨a,h⟩
  obtain ⟨w,hw⟩ := opp
  have wx := ne_of_apply_ne s hw
  have hwy : s w ≠ s y := fun h => hw (h.trans hy.symm)
  obtain ⟨r,hkr,hre,h3,h4⟩ := ha.nested
  obtain ⟨T,ht,h1,h2,hp⟩ := h3 w x y wx (ne_of_apply_ne s hwy) hyx.symm
  have sh1 := h8 w x hw _ ht.2.1 ⟨h1.1, fun i j h => lt_of_le_of_lt hkr (h1.2 _ _ h)⟩
  have sh2 := h8 w y hwy _ ht.2.2.1 ⟨h2.1, fun i j h => lt_of_le_of_lt hkr (h2.2 _ _ h)⟩
  have small := (hf.joint T ht).2.2.1 sh1 sh2
  apply L7b_diagonal (hm.doubly _ ht.2.2.2.1) _ he hp.1
  rcases small with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  exact (L7b_exclude hn hb he hm hf hd hkr hre h8 h4 hw hy hyx.symm hx hp.2 h).elim

theorem diagTab (c : Paint n) (x y : Fin n) :
    ∑ i, tab c x y i i =
      (∑ t, if c s(x,t) = c s(y,t) then (1 : ℝ) else 0) * (6 / n) := by
  have cell (i : C) : tab c x y i i =
      (∑ t, if c s(x,t) = i ∧ c s(y,t) = i then (1 : ℝ) else 0) * (6 / n) := by
    simp [tab]
    ring
  simp_rw [cell]
  rw [← Finset.sum_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro t _
  simp [ite_and, eq_comm]

theorem colBound (hb : Balanced c) (t : Fin n) (i : C) :
    (∑ y, if i = c s(y,t) then (1 : ℝ) else 0) ≤ (n : ℝ) / 6 + 1 := by
  let A := Finset.univ.filter fun y => y ≠ t ∧ c s(t,y) = i
  have sub : (Finset.univ.filter fun y => i = c s(y,t)) ⊆ insert t A := by
    intro y hy
    by_cases hyt : y = t
    · exact Finset.mem_insert.mpr (Or.inl hyt)
    have h : i = c s(y,t) := (Finset.mem_filter.mp hy).2
    have e : s(t,y) = s(y,t) := Sym2.eq_swap
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hyt, by rw [e, h]⟩))
  have hA : A.card = n / 6 := hb t i
  have hs := (Finset.card_le_card sub).trans (Finset.card_insert_le t A)
  rw [hA] at hs
  have hdiv : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr
    exact_mod_cast Nat.div_mul_le_self n 6
  rw [Finset.sum_boole]
  exact le_trans (by exact_mod_cast hs : _ ≤ ((n / 6 : ℕ) : ℝ) + 1)
    (by linarith)

theorem L7c (hn : 10000000000 ≤ n) (hb : Balanced c)
    {x : Fin n} (hx : 5 * otherSize s x ≤ 2 * n)
    (ht : ∀ y, y ≠ x → s x = s y → 19 / 10 ≤ ∑ i, tab c x y i i) : False := by
  have hn' : (10000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have upper : (∑ y, ∑ i, tab c x y i i) ≤ (n : ℝ) + 6 := by
    simp_rw [diagTab]
    rw [← Finset.sum_mul, Finset.sum_comm]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ => colBound hb t (c s(x,t))
    apply le_trans (mul_le_mul_of_nonneg_right hsum (by positivity))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    linarith
  let A := (Finset.univ.filter fun y => ¬ s x ≠ s y).erase x
  have size : n ≤ otherSize s x + (A.card + 1) := by
    have hh := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun y => s x ≠ s y)
    rw [Finset.card_univ, Fintype.card_fin] at hh
    unfold A otherSize
    rw [Finset.card_erase_of_mem (by simp)]
    omega
  have hl : 3 * (n : ℝ) ≤ 5 * ((A.card : ℝ) + 1) := by
    exact_mod_cast (show 3 * n ≤ 5 * (A.card + 1) by omega)
  have lower : (A.card : ℝ) * (19 / 10) ≤ (n : ℝ) + 6 := by
    calc
      _ = ∑ _ ∈ A, (19 / 10 : ℝ) := by simp
      _ ≤ ∑ y ∈ A, ∑ i, tab c x y i i := by
        refine Finset.sum_le_sum fun y hy => ?_
        obtain ⟨hne, hf⟩ := Finset.mem_erase.mp hy
        exact ht y hne (not_not.mp (Finset.mem_filter.mp hf).2)
      _ ≤ ∑ y, ∑ i, tab c x y i i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
        intro y _ _
        exact Finset.sum_nonneg fun i _ => by unfold tab; positivity
      _ ≤ _ := upper
  linarith

theorem sideSum {x y : Fin n} (hxy : s x ≠ s y) : otherSize s x + otherSize s y = n := by
  have compl (z : Fin n) : s y ≠ s z ↔ ¬ (s x ≠ s z) := by
    cases hx : s x <;> cases hy : s y <;> cases hz : s z <;> simp_all
  unfold otherSize
  simp_rw [compl]
  rw [Finset.card_filter_add_card_filter_not]
  simp

theorem oppositeExists (hs : Both s) (x : Fin n) : ∃ y, s x ≠ s y := by
  obtain ⟨a, b, hab⟩ := hs
  by_cases h : s x = s a
  · exact ⟨b, h.symm ▸ hab⟩
  exact ⟨a, h⟩

theorem L7 (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (he : Tiny e) (ha : Near c e k S) (hm : Model S) (hf : Law S)
    (hl : Aligned c S e) (hs : Both s) (hc : Cut c s)
    (hd : Geometry c s k H) : Cubic H := by
  have lower (x : Fin n) : 2 * n < 5 * otherSize s x := by
    by_contra! hx
    have h8 := L7a hn hr hb he ha hf hl hc hd hx
    exact L7c hn hb hx (L7b hn hr hb he ha hm hf hl hs hc hd hx h8)
  intro x i
  obtain ⟨y, hy⟩ := oppositeExists hs x
  obtain ⟨d, hg, hd'⟩ := hd.regular x
  have h1 : 2 * (n : ℝ) < 5 * (otherSize s x : ℝ) := by exact_mod_cast lower x
  have h2 : 5 * (otherSize s x : ℝ) < 3 * (n : ℝ) := by
    have hh : 5 * otherSize s x < 3 * n := by
      have := lower y
      have := sideSum hy
      omega
    exact_mod_cast hh
  rw [hg]
  obtain ⟨h3, h4⟩ := abs_le.mp hd'
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rcases lt_trichotomy d 3 with h | h | h
  · have hle : (d : ℝ) ≤ 2 := by exact_mod_cast (show d ≤ 2 by omega)
    linarith [mul_le_mul_of_nonneg_right hle hn'.le]
  · exact h
  · have hle : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
    linarith [mul_le_mul_of_nonneg_right hle hn'.le]

theorem L9_row (hn : 10000000000 ≤ n) (hb : Balanced c) (z x : Fin n) (l : C) :
    ∃ a, 1 / 1000 < tab c z x l a := by
  by_contra! h
  have sum := Finset.sum_le_sum (s := Finset.univ) fun a _ => L7a_cell hn z x l a (h a)
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at sum
  have eq (t : Fin n) : (∑ a : C, if c s(z,t) = l ∧ c s(x,t) = a then (1 : ℝ) else 0) =
      if c s(z,t) = l then (1 : ℝ) else 0 := by
    by_cases ht : c s(z,t) = l <;> simp [ht]
  simp_rw [eq] at sum
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  push_cast at sum
  linarith only [sum, L7a_freq hn hb z l, hpos]

theorem L9_triangle (hd : Geometry c s k H) (ht : Cubic H) (x : Fin n)
    {i j l : C} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (eij : j ∉ H x i) (eil : l ∉ H x i) (ejl : l ∉ H x j) :
    ∃ B, Bip H x B := by
  let D : Finset C := {i,j,l}
  have size : D.card = 3 := Finset.card_eq_three.mpr ⟨i,j,l,hij,hil,hjl,rfl⟩
  have cs : Dᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, size]
  have inside (a : C) (ha : a ∈ D) : H x a = Dᶜ := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [cs,ht])
    intro b hb
    apply Finset.mem_compl.mpr
    intro hb'
    have eji := (not_congr (hd.symm x i j)).mp eij
    have eli := (not_congr (hd.symm x i l)).mp eil
    have elj := (not_congr (hd.symm x j l)).mp ejl
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at ha hb'
    rcases ha with h | h | h <;> rcases hb' with h' | h' | h' <;>
      subst a <;> subst b <;> first | exact hd.simple _ _ hb | contradiction
  have outside (a : C) (ha : a ∉ D) : H x a = D := by
    symm
    apply Finset.eq_of_subset_of_card_le _ (by rw [size,ht])
    intro b hb
    rw [hd.symm, inside b hb, Finset.mem_compl]
    exact ha
  refine ⟨D,size,?_⟩
  intro a b
  by_cases ha : a ∈ D
  · simp [inside a ha, ha]
  simp [outside a ha, ha]

theorem L9_unique (hd : Geometry c s k H) (ht : Cubic H) (x : Fin n)
    {i j l a : C} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (eij : j ∉ H x i) (eil : l ∉ H x i) (ejl : l ∈ H x j)
    (eaj : j ∉ H x a) (eal : l ∉ H x a) : i = a := by
  let G (b : C) := (H x b)ᶜ.erase b
  have mem (b d : C) : d ∈ G b ↔ d ≠ b ∧ d ∉ H x b := by
    simp only [G, Finset.mem_erase, Finset.mem_compl]
  have ir (b : C) : b ∉ G b := fun h => (mem _ _ |>.mp h).1 rfl
  have sym (b d : C) : d ∈ G b ↔ b ∈ G d := by
    rw [mem, mem, hd.symm x b d]
    exact and_congr (not_congr eq_comm) Iff.rfl
  have deg (b : C) : (G b).card = 2 := by
    unfold G
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr (hd.simple x b)),
      Finset.card_compl, Fintype.card_fin, ht]
  have hja : j ≠ a := by
    rintro rfl
    exact eal ejl
  have hla : l ≠ a := by
    rintro rfl
    exact eaj ((hd.symm _ _ _).mp ejl)
  by_contra hia
  exact L7a_square deg le_rfl ir sym hia hjl
    ((mem _ _).mpr ⟨hij.symm,eij⟩) ((mem _ _).mpr ⟨hil.symm,eil⟩)
    ((mem _ _).mpr ⟨hja,eaj⟩) ((mem _ _).mpr ⟨hla,eal⟩)

theorem L9 (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (hk : Tiny k) (hs : Both s) (hd : Geometry c s k H) (ht : Cubic H)
    (hnb : Common c s H) : ∃ x B, Bip H x B := by
  obtain ⟨x,_,_⟩ := hs
  let i : C := 0
  have size : ((H x i)ᶜ.erase i).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr (hd.simple x i)),
      Finset.card_compl, Fintype.card_fin, ht]
  obtain ⟨j,l,hjl,eq⟩ := Finset.card_eq_two.mp size
  have aux (b : C) (h : b ∈ ({j,l} : Finset C)) : i ≠ b ∧ b ∉ H x i := by
    rw [← eq, Finset.mem_erase, Finset.mem_compl] at h
    exact ⟨h.1.symm,h.2⟩
  obtain ⟨hij,eij⟩ := aux j (by simp)
  obtain ⟨hil,eil⟩ := aux l (by simp)
  by_cases ejl : l ∈ H x j
  · obtain ⟨z,hxz,heavy⟩ := L7a_mass hn hb x hij
    have same : s x = s z := by
      by_contra h
      exact eij ((hd.support x z hxz i j (by linarith only [heavy,hk.2])).mpr h)
    have hj := hnb x z hxz same i j heavy
    obtain ⟨a,large⟩ := L9_row hn hb z x l
    have hl := hnb z x hxz.symm same.symm l a large
    have zji : i ∉ H z j := by rw [← hj]; exact hd.simple x i
    have zjl : l ∉ H z j := by rwa [← hj]
    have zaj : j ∉ H x a := by rw [← hl, hd.symm]; exact zjl
    have zal : l ∉ H x a := by rw [← hl]; exact hd.simple z l
    have eqia := L9_unique hd ht x hij hil hjl eij eil ejl zaj zal
    have zli : i ∉ H z l := by rw [hl, ← eqia]; exact hd.simple x i
    exact ⟨z, L9_triangle hd ht z hjl hij.symm hil.symm zjl zji zli⟩
  exact ⟨x, L9_triangle hd ht x hij hil hjl eij eil ejl⟩

theorem transitionBound (hn : 0 < n) (hk : 0 ≤ k) {x y : Fin n} {A : Finset (Fin n)}
    (h : ∀ t ∈ A, tab c x y (c s(x,t)) (c s(y,t)) ≤ k) :
    (A.card : ℝ) ≤ 6 * k * n := by
  classical
  let E (p : C × C) := A.filter fun t => c s(x,t) = p.1 ∧ c s(y,t) = p.2
  have bound (p : C × C) : ((E p).card : ℝ) ≤ k * n / 6 := by
    by_cases hem : (E p).Nonempty
    · obtain ⟨t, ht⟩ := hem
      obtain ⟨htA, h1, h2⟩ := Finset.mem_filter.mp ht
      have he := h t htA
      rw [h1, h2] at he
      unfold tab at he
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      have hle : (E p).card ≤
          (Finset.univ.filter fun t => c s(x,t) = p.1 ∧ c s(y,t) = p.2).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have hle' := Nat.cast_le (α := ℝ) |>.mpr hle
      linarith [(div_le_iff₀ hn').mp he]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem]
      simp
      positivity
  have hs : A ⊆ Finset.univ.biUnion E := by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨(c s(x,t), c s(y,t)), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨ht, rfl, rfl⟩⟩
  calc
    (A.card : ℝ) ≤ ∑ p, ((E p).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hs).trans Finset.card_biUnion_le
    _ ≤ ∑ _p : C × C, k * n / 6 := Finset.sum_le_sum fun p _ => bound p
    _ = _ := by simp [C]; ring

theorem L8 (hn : 10000000000 ≤ n) (hb : Balanced c)
    (hk : Tiny k) (hd : Geometry c s k H) (ht : Cubic H) : Common c s H := by
  classical
  intro x z _hxz hxz' i j hij
  by_contra hne
  let A := Finset.univ.filter fun t => c s(x,t) = i ∧ c s(z,t) = j
  let U := Finset.univ.filter fun y => s x = s y
  let D := (H x i ∪ H z j)ᶜ
  have dsize : D.card ≤ 2 := by
    have big : 3 < (H x i ∪ H z j).card := by
      by_contra! h
      have hx : H x i = H x i ∪ H z j :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [ht]; exact h)
      have hz : H z j = H x i ∪ H z j :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [ht]; exact h)
      exact hne (hx.trans hz.symm)
    unfold D
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hnr : (10000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have asize : (n : ℝ) / 6000 < A.card := by
    change 1 / 1000 < 6 * (A.card : ℝ) / n at hij
    linarith [(lt_div_iff₀ hpos).mp hij]
  have usize : 49 * (n : ℝ) / 100 ≤ U.card := by
    have he : U.card + otherSize s x = n := by
      unfold U otherSize
      rw [Finset.card_filter_add_card_filter_not]
      simp
    have he' : (U.card : ℝ) + otherSize s x = n := by exact_mod_cast he
    obtain ⟨d, hh, hr⟩ := hd.regular x
    have hd3 : d = 3 := (hh 0).symm.trans (ht _ _)
    rw [hd3] at hr
    push_cast at hr
    linarith [(abs_le.mp hr).2]
  let w (v y t : Fin n) : ℝ := if c s(y,t) ∈ H v (c s(v,t)) then 1 else 0
  have small (v : Fin n) (hv : s x = s v) :
      (∑ t ∈ A, ∑ y ∈ U, w v y t) ≤ (n : ℝ) * (6 * k * n) := by
    rw [Finset.sum_comm]
    have bound (y : Fin n) (hy : y ∈ U) : ∑ t ∈ A, w v y t ≤ 6 * k * n := by
      have hsy := hv.symm.trans (Finset.mem_filter.mp hy).2
      unfold w
      rw [Finset.sum_boole]
      refine transitionBound (x := v) (y := y) (c := c) (by omega) hk.1.le ?_
      intro t ht'
      have hc := (Finset.mem_filter.mp ht').2
      by_cases hvy : v = y
      · subst y
        exact (hd.simple _ _ hc).elim
      by_contra! hlarge
      exact (hd.support v y hvy _ _ hlarge).mp hc hsy
    apply le_trans (Finset.sum_le_sum bound)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hu : U.card ≤ n := by simpa using Finset.card_le_univ U
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu)
      (by have := hk.1; positivity)
  have lower (t : Fin n) (ht' : t ∈ A) :
      (n : ℝ) / 10 ≤ (∑ y ∈ U, w x y t) + ∑ y ∈ U, w z y t := by
    obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp ht').2
    let q (r : C) (y : Fin n) : ℝ := if r = c s(y,t) then 1 else 0
    have mass : (∑ r ∈ D, ∑ y ∈ U, q r y) ≤ 2 * ((n : ℝ) / 6 + 1) := by
      calc
        _ ≤ ∑ r ∈ D, ∑ y, q r y :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) (fun y _ _ => by unfold q; split <;> norm_num)
        _ ≤ ∑ _ ∈ D, ((n : ℝ) / 6 + 1) := Finset.sum_le_sum fun r _ => colBound hb t r
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast dsize) (by positivity)
    have cover (y : Fin n) : (1 : ℝ) ≤ w x y t + w z y t + ∑ r ∈ D, q r y := by
      unfold w q
      rw [h1, h2]
      simp only [Finset.sum_ite_eq', D, Finset.mem_compl, Finset.mem_union]
      split_ifs <;> first | norm_num; done | tauto
    have tot := Finset.sum_le_sum (s := U) fun y _ => cover y
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_comm (s := U) (t := D)] at tot
    linarith
  have big := Finset.sum_le_sum lower
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at big
  have pr := mul_lt_mul_of_pos_right asize hpos
  have pk := mul_le_mul_of_nonneg_right hk.2 (sq_nonneg (n : ℝ))
  linarith only [big, small x rfl, small z hxz', pr, pk, sq_nonneg (n : ℝ)]

theorem fewIncoming (hn : 0 < n) (E : Fin n → Finset (Fin n)) (r : ℝ)
    (h : ∀ z, ((E z).card : ℝ) ≤ r) :
    ∃ a, ((Finset.univ.filter fun z => a ∈ E z).card : ℝ) ≤ r := by
  by_contra! ha
  have hn' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have lt := Finset.sum_lt_sum_of_nonempty hn' fun a _ => ha a
  have eq (a : Fin n) : ((Finset.univ.filter fun z => a ∈ E z).card : ℝ) =
      ∑ z, if a ∈ E z then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
  simp_rw [eq] at lt
  rw [Finset.sum_comm] at lt
  apply (not_le.mpr lt)
  refine Finset.sum_le_sum fun z _ => ?_
  simpa using h z

theorem boolEq (a b d : Bool) : (a = b ↔ a = d) ↔ b = d := by
  cases a <;> cases b <;> cases d <;> decide

theorem complementSize {D : Finset C} (h : D.card = 3) : Dᶜ.card = 3 := by
  simp [Finset.card_compl, h, C]

theorem parityRule {P Q R F G : Prop} (h : (P ↔ Q) ↔ R) (t : (R ↔ F) ↔ G) :
    (Q ↔ G) ↔ (P ↔ F) := by
  tauto

theorem chooseCut {G : Prop} [Decidable G] {D : Finset C} {w : C} {b t : Bool}
    (h : (w ∈ D ↔ b = t) ↔ G) :
    w ∈ (if G then Dᶜ else D) ↔ b ≠ t := by
  by_cases hg : G
  · rw [if_pos hg, Finset.mem_compl, h.mpr hg]
  · rw [if_neg hg]
    tauto

theorem L10 (hn : 10000000000 ≤ n) (hk : Tiny k) (hd : Geometry c s k H)
    (hbi : ∃ x D, Bip H x D) :
    ∃ B : Finset C, B.card = 3 ∧ Few c s B (100 * k) := by
  classical
  obtain ⟨x, D, hD, bip⟩ := hbi
  let good (z t : Fin n) := (c s(x,t) ∈ D ↔ c s(z,t) ∈ D) ↔ s x = s z
  let E (z : Fin n) := Finset.univ.filter fun t => ¬ good z t
  have row (z : Fin n) : ((E z).card : ℝ) ≤ 6 * k * n := by
    refine transitionBound (c := c) (x := x) (y := z) (by omega) hk.1.le ?_
    intro t ht
    have hbad := (Finset.mem_filter.mp ht).2
    by_contra! hlarge
    apply hbad
    by_cases hz : x = z
    · subst z
      simp [good]
    have hs := hd.support x z hz _ _ hlarge
    rw [bip] at hs
    exact not_iff_not.mp hs
  let G (t : Fin n) := c s(x,t) ∈ D ↔ s x = s t
  have rule (z t : Fin n) (ht : t ∉ E z) : (c s(z,t) ∈ D ↔ s z = s t) ↔ G t := by
    have hg : good z t := by simpa [E] using ht
    have hbool := boolEq (s x) (s z) (s t)
    exact parityRule hg hbool
  obtain ⟨a, ha⟩ := fewIncoming (by omega) E _ row
  let A := Finset.univ.filter fun t => a ∈ E t
  let B := if G a then Dᶜ else D
  refine ⟨B, ?_, ?_⟩
  · unfold B
    split
    · exact complementSize hD
    exact hD
  intro z
  have sub : (Finset.univ.filter fun t => Bad c s B z t) ⊆ E z ∪ E a ∪ A := by
    intro t ht
    have hbad := (Finset.mem_filter.mp ht).2.2
    by_contra h
    simp only [Finset.mem_union, A, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at h
    have ht1 := rule a t h.1.2
    have ht2 := rule t a h.2
    have eq : s(t,a) = s(a,t) := Sym2.eq_swap
    rw [eq, show s t = s a ↔ s a = s t from eq_comm] at ht2
    have htt := ht1.symm.trans ht2
    have hzt := (rule z t h.1.1).trans htt
    apply hbad
    exact chooseCut hzt
  have cn := (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have cr : ((Finset.univ.filter fun t => Bad c s B z t).card : ℝ) ≤
      ((E z).card : ℝ) + (E a).card + (A.card : ℝ) := by exact_mod_cast cn
  change (A.card : ℝ) ≤ _ at ha
  linarith only [cr, ha, row z, row a, mul_nonneg hk.1.le (Nat.cast_nonneg (α := ℝ) n)]

theorem L11 (hr : n % 6 = 1) (hb : Balanced c) (hs : Both s) (hB : B.card = 3) :
    ∃ x y, Bad c s B x y := by
  classical
  by_contra h
  have count (x : Fin n) : otherSize s x = 3 * (n / 6) := by
    have good (y : Fin n) : s x ≠ s y ↔ y ≠ x ∧ c s(x,y) ∈ B := by
      by_cases hy : y = x
      · simp [hy]
      have hx : c s(x,y) ∈ B ↔ s x ≠ s y :=
        Classical.byContradiction fun hh => h ⟨x, y, Ne.symm hy, hh⟩
      simp [hy, hx]
    have single (y : Fin n) :
        (if s x ≠ s y then 1 else 0 : ℕ) =
        ∑ j ∈ B, if y ≠ x ∧ c s(x,y) = j then 1 else 0 := by
      by_cases hy : y = x
      · simp [hy]
      simp [good y, hy]
    calc
      otherSize s x = ∑ y : Fin n, if s x ≠ s y then 1 else 0 := by
        rw [← Finset.sum_filter]
        simp [otherSize]
      _ = ∑ j ∈ B, ∑ y : Fin n, if y ≠ x ∧ c s(x,y) = j then 1 else 0 := by
        simp_rw [single]
        rw [Finset.sum_comm]
      _ = 3 * (n / 6) := by simp [hb x, hB]
  obtain ⟨x, y, hxy⟩ := hs
  have part := sideSum hxy
  rw [count, count] at part
  omega

abbrev Pos := Fin 3
abbrev Counts := Pos → Pos → Pos → ℝ

def word (u : Pos → C) (b d r : C) (i j l : Pos) : C → C :=
  ![u i, u j, u l, b, d, r]

def Labels (c : Paint n) (s : Fin n → Bool) (B : Finset C) (x y : Fin n)
    (u : Pos → C) (b d : C) : Prop :=
  (∀ i, u i ∈ B ↔ s x ≠ s y) ∧ (b ∈ B ↔ s x = s y) ∧ (d ∈ B ↔ s x = s y) ∧
  ∀ i j l, i ≠ j → i ≠ l → j ≠ l → Function.Injective (word u b d (c s(x,y)) i j l)

def Walk (c : Paint n) (s : Fin n → Bool) (x y : Fin n) (w : C → C) (f : C → Fin n) : Prop :=
  f 0 = x ∧ f 5 = y ∧ s (f 1) = s y ∧ s (f 2) = s x ∧ s (f 3) = s y ∧ s (f 4) ≠ s x ∧
    ∀ t, f t ≠ f (t+1) ∧ c s(f t, f (t+1)) = w t

open scoped Classical in
noncomputable def walks (c : Paint n) (s : Fin n → Bool) (x y : Fin n) (w : C → C) :=
  Finset.univ.filter (Walk c s x y w)

noncomputable def densities (c : Paint n) (s : Fin n → Bool) (x y : Fin n)
    (u : Pos → C) (b d : C) : Counts := fun i j l =>
  ((walks c s x y (word u b d (c s(x,y)) i j l)).card : ℝ) / (n : ℝ)^4

def Free (W : Counts) : Prop := ∀ i j,
    |W 0 i j + W 1 i j + W 2 i j - 1 / 1296| ≤ 1 / 100000000000 ∧
    |W i 0 j + W i 1 j + W i 2 j - 1 / 1296| ≤ 1 / 100000000000 ∧
    |W i j 0 + W i j 1 + W i j 2 - 1 / 1296| ≤ 1 / 100000000000

def Repeats (W : Counts) : Prop := 1 / 100000000 ≤ W 0 0 0 + W 1 1 1 + W 2 2 2

theorem L12a {x y : Fin n} (hB : B.card = 3) (hxy : Bad c s B x y) :
    ∃ u b d, Labels c s B x y u b d := by
  classical
  let A : Finset C := if s x ≠ s y then B else Bᶜ
  have hA : A.card = 3 := by
    unfold A
    split
    · exact hB
    exact complementSize hB
  have mem (i : C) : i ∈ A ↔ (i ∈ B ↔ s x ≠ s y) := by
    by_cases h : s x = s y <;> simp [A, h]
  let r := c s(x,y)
  have hr : r ∉ A := fun h => hxy.2 ((mem r).mp h)
  have size : (Aᶜ.erase r).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hr), complementSize hA]
  obtain ⟨b, d, hbd, hset⟩ := Finset.card_eq_two.mp size
  have hb : b ≠ r ∧ b ∉ A := by
    have h : b ∈ Aᶜ.erase r := by simp [hset]
    simpa using h
  have hd : d ≠ r ∧ d ∉ A := by
    have h : d ∈ Aᶜ.erase r := by simp [hset]
    simpa using h
  let v : Pos ≃ ↥A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  let u : Pos → C := fun i => (v i).val
  have hu (i : Pos) : u i ∈ A := (v i).property
  have inj : Function.Injective u := fun _ _ h => v.injective (Subtype.ext h)
  have avoid (i : Pos) {j : C} (h : j ∉ A) : u i ≠ j := by
    intro hij
    exact h (hij ▸ hu i)
  have out (i : C) (h : i ∉ A) : i ∈ B ↔ s x = s y := by
    rw [mem] at h
    tauto
  refine ⟨u, b, d, fun i => (mem _).mp (hu i), out _ hb.2, out _ hd.2, ?_⟩
  intro i j l hij hil hjl
  exact inj6 (inj.ne hij) (inj.ne hil) (avoid i hb.2) (avoid i hd.2) (avoid i hr)
    (inj.ne hjl) (avoid j hb.2) (avoid j hd.2) (avoid j hr)
    (avoid l hb.2) (avoid l hd.2) (avoid l hr) hbd hb.1 hd.1

-- Sides, the indicator of a coloured edge, and one summation step.
def L12b_aux1 (s : Fin n → Bool) (X : Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v => s v = X

noncomputable def L12b_aux2 (c : Paint n) (a : C) (v w : Fin n) : ℝ :=
  if v ≠ w ∧ c s(v,w) = a then 1 else 0

noncomputable def L12b_aux3 (c : Paint n) (D : Finset (Fin n)) (a : C)
    (f : Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ w ∈ D, L12b_aux2 c a v w * f w

theorem L12b_aux4 (c : Paint n) (a : C) (v w : Fin n) :
    L12b_aux2 c a v w = L12b_aux2 c a w v := by
  unfold L12b_aux2
  simp only [show s(v,w) = s(w,v) from Sym2.eq_swap, ne_comm]

theorem L12b_aux5 (c : Paint n) (a : C) (v w : Fin n) :
    0 ≤ L12b_aux2 c a v w ∧ L12b_aux2 c a v w ≤ 1 := by
  unfold L12b_aux2
  split <;> norm_num

-- Use the internal vertices as coordinates. The last edge is oriented towards y.
set_option maxHeartbeats 1200000 in
theorem L12b_aux6 (c : Paint n) (s : Fin n → Bool) {x y : Fin n} (hne : x ≠ y)
    (u : Pos → C) (b d : C) (i j l : Pos) :
    densities c s x y u b d i j l =
      L12b_aux3 c (L12b_aux1 s (s y)) (u i)
        (L12b_aux3 c (L12b_aux1 s (s x)) (u j)
          (L12b_aux3 c (L12b_aux1 s (s y)) (u l)
            (L12b_aux3 c (L12b_aux1 s (!(s x))) b (L12b_aux2 c d y)))) x /
              (n : ℝ)^4 := by
  classical
  let X := L12b_aux1 s (s x)
  let Y := L12b_aux1 s (s y)
  let Z := L12b_aux1 s (!(s x))
  let D := Y ×ˢ X ×ˢ Y ×ˢ Z
  let P (p : Fin n × Fin n × Fin n × Fin n) :=
    (x ≠ p.1 ∧ c s(x,p.1) = u i) ∧
    (p.1 ≠ p.2.1 ∧ c s(p.1,p.2.1) = u j) ∧
    (p.2.1 ≠ p.2.2.1 ∧ c s(p.2.1,p.2.2.1) = u l) ∧
    (p.2.2.1 ≠ p.2.2.2 ∧ c s(p.2.2.1,p.2.2.2) = b) ∧
    (p.2.2.2 ≠ y ∧ c s(p.2.2.2,y) = d)
  have zmem (v : Fin n) : v ∈ Z ↔ s v ≠ s x := by
    simp only [Z, L12b_aux1, Finset.mem_filter, Finset.mem_univ, true_and]
    cases s v <;> cases s x <;> decide
  have mem (p q r t : Fin n) :
      (p,q,r,t) ∈ D ↔ s p = s y ∧ s q = s x ∧ s r = s y ∧ s t ≠ s x := by
    simp only [D, Finset.mem_product, zmem]
    simp [X, Y, L12b_aux1]
  have eq :
      (walks c s x y (word u b d (c s(x,y)) i j l)).card = (D.filter P).card := by
    refine Finset.card_bij (fun f _ => (f 1,f 2,f 3,f 4)) ?_ ?_ ?_
    · intro f hf
      obtain ⟨h0, h5, h1, h2, h3, h4, he⟩ := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨(mem _ _ _ _).mpr ⟨h1,h2,h3,h4⟩, ?_⟩
      have e0 : f 0 ≠ f 1 ∧ c s(f 0,f 1) = u i := he 0
      have e4 : f 4 ≠ f 5 ∧ c s(f 4,f 5) = d := he 4
      rw [h0] at e0
      rw [h5] at e4
      exact ⟨e0, he 1, he 2, he 3, e4⟩
    · intro f hf g hg h
      obtain ⟨f0, f5, -⟩ := (Finset.mem_filter.mp hf).2
      obtain ⟨g0, g5, -⟩ := (Finset.mem_filter.mp hg).2
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1,h2,h3,h4⟩ := h
      funext t
      fin_cases t
      · exact f0.trans g0.symm
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact f5.trans g5.symm
    · rintro ⟨p,q,r,t⟩ h
      obtain ⟨hm, e0, e1, e2, e3, e4⟩ := Finset.mem_filter.mp h
      obtain ⟨h1,h2,h3,h4⟩ := (mem _ _ _ _).mp hm
      refine ⟨![x,p,q,r,t,y], Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl,rfl,h1,h2,h3,h4,?_⟩, rfl⟩
      intro a
      fin_cases a
      · exact e0
      · exact e1
      · exact e2
      · exact e3
      · exact e4
      · exact ⟨hne.symm, congrArg c (show s(y,x) = s(x,y) from Sym2.eq_swap)⟩
  unfold densities
  rw [eq]
  congr 1
  have repr : ((D.filter P).card : ℝ) = ∑ p ∈ D, if P p then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [repr]
  simp only [D, Finset.sum_product, L12b_aux3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  rw [L12b_aux4 c d y t]
  simp only [P, L12b_aux2, ite_mul, one_mul, zero_mul, ← ite_and]

-- Simultaneous degree bounds for all starting vertices on one side.
def L12b_aux7 (c : Paint n) (V W : Finset (Fin n)) (a : C) (L U : ℝ) : Prop :=
  ∀ v ∈ V, L ≤ ∑ w ∈ W, L12b_aux2 c a v w ∧ (∑ w ∈ W, L12b_aux2 c a v w) ≤ U

theorem L12b_aux8 (hn : 1000000000000000 ≤ n) (hr : n % 6 = 1)
    (hb : Balanced c) (herr : Few c s B (1 / 1000000000000000))
    {a : C} {X Y : Bool} (ha : a ∈ B ↔ X ≠ Y) :
    L12b_aux7 c (L12b_aux1 s X) (L12b_aux1 s Y) a
      ((n : ℝ) / 6 - 2 * (1 / 1000000000000000) * n) (n / 6) := by
  classical
  intro v hv
  have hv' : s v = X := (Finset.mem_filter.mp hv).2
  let A := Finset.univ.filter fun w => w ≠ v ∧ c s(v,w) = a
  let F := (L12b_aux1 s Y).filter fun w => v ≠ w ∧ c s(v,w) = a
  let E := Finset.univ.filter fun w => Bad c s B v w
  have fe : (∑ w ∈ L12b_aux1 s Y, L12b_aux2 c a v w) = (F.card : ℝ) := by
    simp only [F, L12b_aux2, Finset.sum_boole]
  have fa : F ⊆ A := by
    intro w hw
    obtain ⟨-, hne, he⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, he⟩
  have af : A ⊆ F ∪ E := by
    intro w hw
    obtain ⟨hu, hne, he⟩ := Finset.mem_filter.mp hw
    by_cases h : s w = Y
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hu,h⟩, hne.symm, he⟩)
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,hne.symm,?_⟩)
    rw [he, ha, hv']
    exact fun eq => h ((boolEq X (s w) Y).mp (not_iff_not.mp eq.symm))
  have h1 : (F.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card fa
  have h2 : (A.card : ℝ) ≤ F.card + (E.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card af).trans (Finset.card_union_le _ _)
  have he : (E.card : ℝ) ≤ 1 / 1000000000000000 * n := herr v
  have h3 : (n : ℝ) = 6 * (A.card : ℝ) + 1 := by
    have : A.card = n / 6 := hb v a
    exact_mod_cast (show n = 6 * A.card + 1 by omega)
  have h4 : (1000000000000000 : ℝ) ≤ n := by exact_mod_cast hn
  rw [fe]
  constructor <;> linarith only [h1,h2,h3,h4,he]

-- On the two sides, the three indicators add to one except at errors or loops.
open scoped Classical in
set_option maxHeartbeats 800000 in
theorem L12b_aux9 (hB : B.card = 3) {u : Pos → C} {X Y : Bool}
    (hu : ∀ i, u i ∈ B ↔ X ≠ Y)
    (h01 : u 0 ≠ u 1) (h02 : u 0 ≠ u 2) (h12 : u 1 ≠ u 2)
    (v w : Fin n) (hv : s v = X) (hw : s w = Y) :
    L12b_aux2 c (u 0) v w + L12b_aux2 c (u 1) v w + L12b_aux2 c (u 2) v w =
    if w = v ∨ Bad c s B v w then (0 : ℝ) else 1 := by
  classical
  let A : Finset C := if X ≠ Y then B else Bᶜ
  have mem (r : C) : r ∈ A ↔ (r ∈ B ↔ X ≠ Y) := by
    by_cases h : X = Y <;> simp [A, h]
  have hA : A.card = 3 := by
    unfold A
    split
    · exact hB
    exact complementSize hB
  have un : A = {u 0, u 1, u 2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro r h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> exact (mem _).mpr (hu _)
    rw [hA]
    simp [h01, h02, h12]
  by_cases he : w = v
  · subst w
    simp [L12b_aux2]
  have good : (c s(v,w) = u 0 ∨ c s(v,w) = u 1 ∨ c s(v,w) = u 2) ↔
      (c s(v,w) ∈ B ↔ X ≠ Y) := by
    rw [← mem, un]
    simp
  simp only [L12b_aux2, he, false_or, Bad, hv, hw, ← good]
  by_cases h0 : c s(v,w) = u 0
  · simp [h0,h01,h02, Ne.symm he]
  by_cases h1 : c s(v,w) = u 1
  · simp [h1,h01.symm,h12, Ne.symm he]
  by_cases h2 : c s(v,w) = u 2 <;> simp [h0,h1,h2,h02.symm,h12.symm, Ne.symm he]

def L12b_aux10 (c : Paint n) (V W : Finset (Fin n)) (u : Pos → C) (e : ℝ) : Prop :=
  ∀ (f : Fin n → ℝ) (M : ℝ), 0 ≤ M → (∀ w ∈ W, 0 ≤ f w ∧ f w ≤ M) →
    ∀ v ∈ V,
      (∑ w ∈ W, f w) - e * M ≤
        L12b_aux3 c W (u 0) f v + L12b_aux3 c W (u 1) f v + L12b_aux3 c W (u 2) f v ∧
      L12b_aux3 c W (u 0) f v + L12b_aux3 c W (u 1) f v + L12b_aux3 c W (u 2) f v ≤
        ∑ w ∈ W, f w

set_option maxHeartbeats 600000 in
theorem L12b_aux11 (hn : 1000000000000000 ≤ n) (hB : B.card = 3)
    (herr : Few c s B (1 / 1000000000000000))
    {u : Pos → C} {X Y : Bool} (hu : ∀ i, u i ∈ B ↔ X ≠ Y)
    (h01 : u 0 ≠ u 1) (h02 : u 0 ≠ u 2) (h12 : u 1 ≠ u 2) :
    L12b_aux10 c (L12b_aux1 s X) (L12b_aux1 s Y) u (2 * (1 / 1000000000000000) * n) := by
  classical
  intro f M hM hf v hv
  let D := L12b_aux1 s Y
  let E := Finset.univ.filter fun w => Bad c s B v w
  let F := D.filter fun w => w = v ∨ Bad c s B v w
  have sub : F ⊆ insert v E := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with rfl | he
    · exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  have size : (F.card : ℝ) ≤ 2 * (1 / 1000000000000000) * n := by
    have h1 : (F.card : ℝ) ≤ (E.card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have h2 : (E.card : ℝ) ≤ 1 / 1000000000000000 * n := herr v
    have h3 : (1000000000000000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [h1,h2,h3]
  have loss : (∑ w ∈ F, f w) ≤ 2 * (1 / 1000000000000000) * n * M := by
    calc
      _ ≤ ∑ _w ∈ F, M := Finset.sum_le_sum fun w hw => (hf w (Finset.mem_filter.mp hw).1).2
      _ = (F.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right size hM
  have pos : 0 ≤ ∑ w ∈ F, f w :=
    Finset.sum_nonneg fun w hw => (hf w (Finset.mem_filter.mp hw).1).1
  have eq : L12b_aux3 c D (u 0) f v + L12b_aux3 c D (u 1) f v + L12b_aux3 c D (u 2) f v =
      (∑ w ∈ D, f w) - ∑ w ∈ F, f w := by
    unfold L12b_aux3 F
    rw [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← add_mul, ← add_mul, L12b_aux9 (c := c) hB hu h01 h02 h12 v w
      (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2]
    split <;> simp
  rw [eq]
  exact ⟨sub_le_sub_left loss _, sub_le_self _ pos⟩

-- Row estimates apply to every function in a constant interval.
theorem L12b_aux12 {V W : Finset (Fin n)} {a : C} {L U l r : ℝ}
    (h : L12b_aux7 c V W a L U) {f : Fin n → ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hf : ∀ w ∈ W, l ≤ f w ∧ f w ≤ r) :
    ∀ v ∈ V, L * l ≤ L12b_aux3 c W a f v ∧ L12b_aux3 c W a f v ≤ U * r := by
  intro v hv
  constructor
  · refine (mul_le_mul_of_nonneg_right (h v hv).1 hl).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun w hw =>
      mul_le_mul_of_nonneg_left (hf w hw).1 (L12b_aux5 c a v w).1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (h v hv).2 hr)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun w hw =>
      mul_le_mul_of_nonneg_left (hf w hw).2 (L12b_aux5 c a v w).1

-- Transpose one step. This also applies to a weighted sum in the repeat estimate.
theorem L12b_aux13 (c : Paint n) (V W : Finset (Fin n)) (a : C)
    (f g : Fin n → ℝ) :
    (∑ v ∈ V, g v * L12b_aux3 c W a f v) =
      ∑ w ∈ W, f w * L12b_aux3 c V a g w := by
  simp only [L12b_aux3, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  rw [L12b_aux4 c a v w]
  ring

-- Column estimates control the total after extending a suffix.
theorem L12b_aux14 {V W : Finset (Fin n)} {a : C} {L U : ℝ}
    (h : L12b_aux7 c W V a L U) {f : Fin n → ℝ} (hf : ∀ w ∈ W, 0 ≤ f w) :
    L * (∑ w ∈ W, f w) ≤ ∑ v ∈ V, L12b_aux3 c W a f v ∧
      (∑ v ∈ V, L12b_aux3 c W a f v) ≤ U * (∑ w ∈ W, f w) := by
  have eq := L12b_aux13 c V W a f (fun _ => 1)
  simp only [one_mul, L12b_aux3, mul_one] at eq
  unfold L12b_aux3
  rw [eq, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun w hw => ?_
    rw [mul_comm L]
    exact mul_le_mul_of_nonneg_left (h w hw).1 (hf w hw)
  · refine Finset.sum_le_sum fun w hw => ?_
    rw [mul_comm U]
    exact mul_le_mul_of_nonneg_left (h w hw).2 (hf w hw)

-- A suffix has k more internal vertices after its current start.
def L12b_aux15 (V : Finset (Fin n)) (f : Fin n → ℝ) (N L U : ℝ) (k : ℕ) : Prop :=
  (∀ v ∈ V, 0 ≤ f v ∧ f v ≤ N^k) ∧
  L^(k+1) ≤ ∑ v ∈ V, f v ∧ (∑ v ∈ V, f v) ≤ U^(k+1)

theorem L12b_aux16 {V W : Finset (Fin n)} {a : C} {N L U : ℝ} {k : ℕ}
    (hl : 0 ≤ L) (hu : 0 ≤ U) (hN : U ≤ N)
    (h : L12b_aux7 c V W a L U) (ht : L12b_aux7 c W V a L U)
    {f : Fin n → ℝ} (hf : L12b_aux15 W f N L U k) :
    L12b_aux15 V (L12b_aux3 c W a f) N L U (k+1) := by
  have hn := hu.trans hN
  have hm := L12b_aux14 (f := f) ht fun w hw => (hf.1 w hw).1
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hv' := L12b_aux12 (f := f) h le_rfl (pow_nonneg hn k) hf.1 v hv
    rw [mul_zero] at hv'
    rw [pow_succ' N k]
    exact ⟨hv'.1,
      hv'.2.trans (mul_le_mul_of_nonneg_right hN (pow_nonneg hn k))⟩
  · rw [pow_succ' L (k+1)]
    exact (mul_le_mul_of_nonneg_left hf.2.1 hl).trans hm.1
  · rw [pow_succ' U (k+1)]
    exact hm.2.trans (mul_le_mul_of_nonneg_left hf.2.2 hu)

theorem L12b_aux17 {V W : Finset (Fin n)} {u : Pos → C} {N L U e : ℝ} {k : ℕ}
    (hn : 0 ≤ N) (h : L12b_aux10 c V W u e)
    {f : Fin n → ℝ} (hf : L12b_aux15 W f N L U k) :
    ∀ v ∈ V, L^(k+1) - e * N^k ≤
      L12b_aux3 c W (u 0) f v + L12b_aux3 c W (u 1) f v + L12b_aux3 c W (u 2) f v ∧
      L12b_aux3 c W (u 0) f v + L12b_aux3 c W (u 1) f v + L12b_aux3 c W (u 2) f v ≤
        U^(k+1) := by
  intro v hv
  have z := h f _ (pow_nonneg hn k) hf.1 v hv
  exact ⟨(sub_le_sub_right hf.2.1 _).trans z.1, z.2.trans hf.2.2⟩

-- Data used in both the free and the repeated sums. The function h counts
-- the two-edge tails starting on Y.
def L12b_aux18 (c : Paint n) (X Y : Finset (Fin n)) (u : Pos → C)
    (h : Fin n → ℝ) (N : ℝ) : Prop :=
  let e := 2 * (1 / 1000000000000000) * N
  let L := N / 6 - e
  let U := N / 6
  (∀ i, L12b_aux7 c X Y (u i) L U) ∧ (∀ i, L12b_aux7 c Y X (u i) L U) ∧
  L12b_aux10 c X Y u e ∧ L12b_aux10 c Y X u e ∧ L12b_aux15 Y h N L U 1

set_option maxHeartbeats 600000 in
theorem L12b_aux19 (hn : 1000000000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (hB : B.card = 3) (herr : Few c s B (1 / 1000000000000000))
    {x y : Fin n} {u : Pos → C} {b d : C} (hw : Labels c s B x y u b d) :
    L12b_aux18 c (L12b_aux1 s (s x)) (L12b_aux1 s (s y)) u
      (L12b_aux3 c (L12b_aux1 s (!(s x))) b (L12b_aux2 c d y)) n := by
  have hin := hw.2.2.2 0 1 2 (by decide) (by decide) (by decide)
  have h01 : u 0 ≠ u 1 := hin.ne (show (0 : C) ≠ 1 by decide)
  have h02 : u 0 ≠ u 2 := hin.ne (show (0 : C) ≠ 2 by decide)
  have h12 : u 1 ≠ u 2 := hin.ne (show (1 : C) ≠ 2 by decide)
  have hrev (i : Pos) : u i ∈ B ↔ s y ≠ s x := (hw.1 i).trans ne_comm
  refine ⟨fun i => L12b_aux8 hn hr hb herr (hw.1 i),
    fun i => L12b_aux8 hn hr hb herr (hrev i),
    L12b_aux11 hn hB herr hw.1 h01 h02 h12, L12b_aux11 hn hB herr hrev h01 h02 h12, ?_⟩
  have flip : s x = s y ↔ s y ≠ !(s x) := by
    cases s x <;> cases s y <;> decide
  have hb' := hw.2.1.trans flip
  have hd' := hw.2.2.1.trans flip
  have hb'' := hb'.trans ne_comm
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  refine L12b_aux16 (k := 0) (by linarith only [hn']) (by positivity)
    (by linarith only [hn']) (L12b_aux8 hn hr hb herr hb') (L12b_aux8 hn hr hb herr hb'') ?_
  have hy : y ∈ L12b_aux1 s (s y) := by simp [L12b_aux1]
  refine ⟨fun z _ => ?_, ?_⟩
  · rw [pow_zero]
    exact L12b_aux5 c d y z
  · simpa using L12b_aux8 hn hr hb herr hd' y hy

theorem L12b_aux20 (c : Paint n) (W : Finset (Fin n)) (a : C)
    (f g h : Fin n → ℝ) (v : Fin n) :
    L12b_aux3 c W a (fun w => f w + g w + h w) v =
      L12b_aux3 c W a f v + L12b_aux3 c W a g v + L12b_aux3 c W a h v := by
  simp only [L12b_aux3, mul_add, Finset.sum_add_distrib]

-- The three alternatives correspond to zero, one or two fixed initial steps.
set_option maxHeartbeats 1200000 in
theorem L12b_aux21 {N : ℝ} (hn : 0 < N) :
    let e := 2 * (1 / 1000000000000000) * N
    let L := N / 6 - e
    let U := N / 6
    0 ≤ L^3 - e * N^2 ∧ 0 ≤ L^2 - e * N^1 ∧
    ∀ r : ℝ, (L^4 - e * N^3 ≤ r ∨ L * (L^3 - e * N^2) ≤ r ∨
      L * (L * (L^2 - e * N^1)) ≤ r) → r ≤ U^4 →
      |r / N^4 - 1 / 1296| ≤ 1 / 100000000000 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · linarith only [pow_nonneg hn.le 3]
  · linarith only [pow_nonneg hn.le 2]
  intro r hr hu
  have lower : 1/1296 - 1/100000000000 ≤ r / N^4 := by
    rw [le_div_iff₀ (pow_pos hn 4)]
    rcases hr with h | h | h <;> linarith only [h, pow_nonneg hn.le 4]
  have upper : r / N^4 ≤ 1/1296 := by
    rw [div_le_iff₀ (pow_pos hn 4)]
    linarith only [hu]
  rw [abs_le]
  constructor <;> linarith only [lower,upper]

set_option maxHeartbeats 1500000 in
theorem L12b_aux22 {X Y : Finset (Fin n)} {x : Fin n} {u : Pos → C}
    {h : Fin n → ℝ} {N : ℝ} (hn : 0 < N) (hx : x ∈ X)
    (hd : L12b_aux18 c X Y u h N) :
    Free (fun i j l => L12b_aux3 c Y (u i)
      (L12b_aux3 c X (u j) (L12b_aux3 c Y (u l) h)) x / N^4) := by
  let e := 2 * (1 / 1000000000000000) * N
  let L := N / 6 - e
  let U := N / 6
  have hl : 0 ≤ L := by unfold L e; linarith
  have hu : 0 ≤ U := by unfold U; positivity
  have hu' : U ≤ N := by unfold U; linarith
  obtain ⟨hxy,hyx,fxy,fyx,hs⟩ := hd
  obtain ⟨p3,p2,finish⟩ := L12b_aux21 hn
  intro i j
  have ht := L12b_aux16 hl hu hu' (hxy j) (hyx j) hs
  have hq := L12b_aux16 hl hu hu' (hyx i) (hxy i) ht
  simp only [← add_div]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := L12b_aux17 hn.le fxy hq x hx
    exact finish _ (.inl h1.1) h1.2
  · have h2 := L12b_aux12 (hxy i) p3 (pow_nonneg hu 3)
      (L12b_aux17 hn.le fyx ht) x hx
    rw [L12b_aux20] at h2
    refine finish _ (.inr (.inl h2.1)) ?_
    rw [pow_succ' U 3]
    exact h2.2
  · have h3 := L12b_aux12 (hyx j) p2 (pow_nonneg hu 2)
      (L12b_aux17 hn.le fxy hs)
    have h4 := L12b_aux12 (hxy i) (mul_nonneg hl p2) (mul_nonneg hu (pow_nonneg hu 2))
      h3 x hx
    have hadd := funext (L12b_aux20 c X (u j) (L12b_aux3 c Y (u 0) h)
      (L12b_aux3 c Y (u 1) h) (L12b_aux3 c Y (u 2) h))
    rw [hadd, L12b_aux20] at h4
    refine finish _ (.inr (.inr h4.1)) ?_
    rw [pow_succ' U 3, pow_succ' U 2]
    exact h4.2

theorem L12b (hn : 1000000000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (hB : B.card = 3) (herr : Few c s B (1 / 1000000000000000))
    {x y : Fin n} (hxy : Bad c s B x y) {u : Pos → C} {b d : C}
    (hw : Labels c s B x y u b d) : Free (densities c s x y u b d) := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : x ∈ L12b_aux1 s (s x) := by simp [L12b_aux1]
  have h := L12b_aux22 hpos hx (L12b_aux19 hn hr hb hB herr hw)
  intro i j
  simp only [L12b_aux6 c s hxy.1]
  exact h i j

-- Weight the vertices available for both positions 1 and 3 by their tail count.
-- For each middle vertex, the squared weighted sum is at most N times
-- the number of repeated-colour walks through that vertex.
theorem L12c_aux1 (c : Paint n) (Y : Finset (Fin n)) (a : C) (x v : Fin n)
    {h : Fin n → ℝ} {N : ℝ} (hh : ∀ w ∈ Y, 0 ≤ h w ∧ h w ≤ N) :
    (L12b_aux3 c Y a (fun w => L12b_aux2 c a x w * h w) v)^2 ≤
      N * (L12b_aux3 c Y a h v * L12b_aux3 c Y a (L12b_aux2 c a x) v) := by
  let g := fun w => L12b_aux2 c a x w * h w
  have hg : 0 ≤ L12b_aux3 c Y a g v := by
    exact Finset.sum_nonneg fun w hw => mul_nonneg (L12b_aux5 c a v w).1
      (mul_nonneg (L12b_aux5 c a x w).1 (hh w hw).1)
  have hp : 0 ≤ L12b_aux3 c Y a h v :=
    Finset.sum_nonneg fun w hw => mul_nonneg (L12b_aux5 c a v w).1 (hh w hw).1
  have h1 : L12b_aux3 c Y a g v ≤ L12b_aux3 c Y a h v := by
    refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (L12b_aux5 c a v w).1
    exact mul_le_of_le_one_left (hh w hw).1 (L12b_aux5 c a x w).2
  have h2 : L12b_aux3 c Y a g v ≤ N * L12b_aux3 c Y a (L12b_aux2 c a x) v := by
    unfold L12b_aux3
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    unfold g
    rw [← mul_assoc, mul_comm N]
    exact mul_le_mul_of_nonneg_left (hh w hw).2
      (mul_nonneg (L12b_aux5 c a v w).1 (L12b_aux5 c a x w).1)
  rw [sq, mul_left_comm N]
  exact mul_le_mul h1 h2 hg hp

-- Sum a tangent lower bound on the squares, with an arbitrary slope 2t.
set_option maxHeartbeats 600000 in
theorem L12c_aux2 {X Y : Finset (Fin n)} {a : C} (x : Fin n)
    {h : Fin n → ℝ} {N L U t : ℝ} (hX : (X.card : ℝ) ≤ N)
    (ht : 0 ≤ t) (hh : ∀ w ∈ Y, 0 ≤ h w ∧ h w ≤ N)
    (hd : L12b_aux7 c Y X a L U) :
    2 * t * (L * L12b_aux3 c Y a h x) ≤
      N * L12b_aux3 c Y a (L12b_aux3 c X a (L12b_aux3 c Y a h)) x + N * t^2 := by
  let g := fun w => L12b_aux2 c a x w * h w
  let A := L12b_aux3 c Y a g
  let P := L12b_aux3 c Y a h
  let Q := L12b_aux3 c Y a (L12b_aux2 c a x)
  have hg (w) (hw : w ∈ Y) : 0 ≤ g w :=
    mul_nonneg (L12b_aux5 c a x w).1 (hh w hw).1
  have low : L * L12b_aux3 c Y a h x ≤ ∑ v ∈ X, A v :=
    (L12b_aux14 hd hg).1
  have bound (v) : 2 * t * A v ≤ N * (P v * Q v) + t^2 := by
    have ha : (A v)^2 ≤ N * (P v * Q v) := L12c_aux1 c Y a x v hh
    linarith only [ha, sq_nonneg (A v - t)]
  have eq : L12b_aux3 c Y a (L12b_aux3 c X a P) x = ∑ v ∈ X, P v * Q v :=
    L12b_aux13 c Y X a P (L12b_aux2 c a x)
  rw [eq]
  calc
    _ ≤ 2 * t * ∑ v ∈ X, A v := mul_le_mul_of_nonneg_left low (by positivity)
    _ ≤ ∑ v ∈ X, (N * (P v * Q v) + t^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => bound v
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hX (sq_nonneg t))

set_option maxHeartbeats 1200000 in
theorem L12c_aux3 {X Y : Finset (Fin n)} {x : Fin n} {u : Pos → C}
    {h : Fin n → ℝ} {N : ℝ} (hn : 0 < N) (hx : x ∈ X) (hX : (X.card : ℝ) ≤ N)
    (hd : L12b_aux18 c X Y u h N) :
    Repeats (fun i j l => L12b_aux3 c Y (u i)
      (L12b_aux3 c X (u j) (L12b_aux3 c Y (u l) h)) x / N^4) := by
  let e := 2 * (1 / 1000000000000000) * N
  let L := N / 6 - e
  let t := N^2 / 1000
  have hl : 0 ≤ L := by unfold L e; linarith
  have ht : 0 ≤ t := by unfold t; positivity
  obtain ⟨-,hyx,fxy,-,hs⟩ := hd
  have hh : ∀ w ∈ Y, 0 ≤ h w ∧ h w ≤ N := by simpa using hs.1
  have bound (i : Pos) := L12c_aux2 x hX ht hh (hyx i)
  have total : L^2 - e * N ≤ L12b_aux3 c Y (u 0) h x +
      L12b_aux3 c Y (u 1) h x + L12b_aux3 c Y (u 2) h x := by
    simpa only [pow_one] using (L12b_aux17 hn.le fxy hs x hx).1
  have low := mul_le_mul_of_nonneg_left total (show 0 ≤ 2 * t * L by positivity)
  unfold Repeats
  simp only [← add_div]
  rw [le_div_iff₀ (pow_pos hn 4)]
  apply le_of_mul_le_mul_left _ hn
  have h0 := bound 0
  have h1 := bound 1
  have h2 := bound 2
  dsimp only [t,L,e] at h0 h1 h2 low
  linarith only [low,h0,h1,h2,pow_pos hn 5]

theorem L12c (hn : 1000000000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (hB : B.card = 3) (herr : Few c s B (1 / 1000000000000000))
    {x y : Fin n} (hxy : Bad c s B x y) {u : Pos → C} {b d : C}
    (hw : Labels c s B x y u b d) : Repeats (densities c s x y u b d) := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : x ∈ L12b_aux1 s (s x) := by simp [L12b_aux1]
  have hX : ((L12b_aux1 s (s x)).card : ℝ) ≤ n := by
    have h : (L12b_aux1 s (s x)).card ≤ n := by
      simpa using Finset.card_le_univ (L12b_aux1 s (s x))
    exact_mod_cast h
  have h := L12c_aux3 hpos hx hX (L12b_aux19 hn hr hb hB herr hw)
  unfold Repeats
  simp only [L12b_aux6 c s hxy.1]
  exact h

-- The unrestricted sum minus the three pair equalities, after cancellation.
theorem L12d {W : Counts} (hf : Free W) (hr : Repeats W) :
    ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ 1 / 10000000000 < W i j l := by
  by_contra! h
  unfold Repeats at hr
  have low (i j) := (abs_le.mp (hf i j).1).1
  have mid (i) := (abs_le.mp (hf i i).2.1).2
  have last (i) := (abs_le.mp (hf i i).2.2).2
  linarith only [hr, low 0 1, low 1 0, low 0 2, low 2 0, low 1 2, low 2 1,
    mid 0, mid 1, mid 2, last 0, last 1, last 2,
    h 0 1 2 (by decide) (by decide) (by decide), h 0 2 1 (by decide) (by decide) (by decide),
    h 1 0 2 (by decide) (by decide) (by decide), h 1 2 0 (by decide) (by decide) (by decide),
    h 2 0 1 (by decide) (by decide) (by decide), h 2 1 0 (by decide) (by decide) (by decide)]

def freeSlots (r : C) := ((Finset.univ.erase (0 : C)).erase 5).erase r

def clashes (x y : Fin n) (p : C × C) : Finset (C → Fin n) :=
  Finset.univ.filter fun f => f 0 = x ∧ f 5 = y ∧ p.1 ≠ 0 ∧ p.1 ≠ 5 ∧
    p.1 ≠ p.2 ∧ f p.1 = f p.2

theorem clashBound (x y : Fin n) (p : C × C) : (clashes x y p).card ≤ n^3 := by
  classical
  by_cases h : (clashes x y p).Nonempty
  · obtain ⟨f, hf⟩ := h
    obtain ⟨-, -, h0, h5, hne, -⟩ := (Finset.mem_filter.mp hf).2
    have size : ∀ r : C, r ≠ 0 → r ≠ 5 → (freeSlots r).card = 3 := by decide +kernel
    let R := ↥(freeSlots p.1)
    let drop : (C → Fin n) → R → Fin n := fun g t => g t.val
    calc
      _ ≤ (Finset.univ : Finset (R → Fin n)).card := by
        refine Finset.card_le_card_of_injOn drop (fun _ _ => Finset.mem_univ _) ?_
        intro u hu v hv eq
        obtain ⟨u0, u5, -, -, -, up⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨v0, v5, -, -, -, vp⟩ := (Finset.mem_filter.mp hv).2
        have rest (i : C) (hi : i ≠ p.1) : u i = v i := by
          by_cases hi0 : i = 0
          · subst i
            exact u0.trans v0.symm
          by_cases hi5 : i = 5
          · subst i
            exact u5.trans v5.symm
          exact congrFun eq (⟨i, by simp [freeSlots, hi, hi0, hi5]⟩ : R)
        funext i
        by_cases hi : i = p.1
        · subst i
          exact up.trans ((rest _ hne.symm).trans vp.symm)
        exact rest _ hi
      _ = n^3 := by simp [R, size _ h0 h5]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem L12e (hn : 1000000000000000 ≤ n) {x y : Fin n} (hxy : x ≠ y)
    {w : C → C} (hw : Function.Injective w)
    (hbig : 1 / 10000000000 < ((walks c s x y w).card : ℝ) / (n : ℝ)^4) :
    ∃ f, RainbowC6 c f := by
  classical
  by_contra hno
  have sub : walks c s x y w ⊆ Finset.univ.biUnion (clashes x y) := by
    intro f hf
    have h := (Finset.mem_filter.mp hf).2
    obtain ⟨h0, h5, -, -, -, -, hed⟩ := h
    have hni : ¬ Function.Injective f := by
      intro hin
      apply hno
      refine ⟨f, hin, ?_⟩
      have he : (fun i : C => c s(f i, f (i+1))) = w := funext fun i => (hed i).2
      rw [he]
      exact hw
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨r, t, he, hne⟩ := hni
    have add (i j : C) (hi : i ≠ 0 ∧ i ≠ 5) (hd : i ≠ j) (heq : f i = f j) :
        f ∈ Finset.univ.biUnion (clashes x y) :=
      Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h5, hi.1, hi.2, hd, heq⟩⟩
    by_cases hr : r ≠ 0 ∧ r ≠ 5
    · exact add r t hr hne he
    by_cases ht : t ≠ 0 ∧ t ≠ 5
    · exact add t r ht hne.symm he.symm
    have ends (i : C) (hh : ¬ (i ≠ 0 ∧ i ≠ 5)) : i = 0 ∨ i = 5 := by tauto
    rcases ends r hr with rfl | rfl <;> rcases ends t ht with rfl | rfl <;> grind
  have bound : (walks c s x y w).card ≤ 36 * n^3 := by
    calc
      _ ≤ (Finset.univ.biUnion (clashes x y)).card := Finset.card_le_card sub
      _ ≤ ∑ p, (clashes x y p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : C × C, n^3 := Finset.sum_le_sum fun p _ => clashBound x y p
      _ = _ := by simp [C]
  have hn' : (1000000000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have b : ((walks c s x y w).card : ℝ) ≤ 36 * (n : ℝ)^3 := by exact_mod_cast bound
  have hpos : 0 < (n : ℝ) := by linarith
  have hlarge := (lt_div_iff₀ (pow_pos hpos 4)).mp hbig
  have hmul := mul_le_mul_of_nonneg_right hn' (pow_nonneg hpos.le 3)
  linarith only [hlarge, b, hmul, pow_nonneg hpos.le 3]

theorem L12 :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n ≥ N, n % 6 = 1 → ∀ c : Paint n,
      Balanced c → ∀ s B, Finset.card B = 3 → Few c s B a →
      ∀ x y, Bad c s B x y → ∃ f, RainbowC6 c f := by
  refine ⟨1 / 1000000000000000, by norm_num, 1000000000000000, ?_⟩
  intro n hn hr c hb s B hB herr x y hxy
  obtain ⟨u, b, d, hw⟩ := L12a hB hxy
  have hf := L12b hn hr hb hB herr hxy hw
  have hrp := L12c hn hr hb hB herr hxy hw
  obtain ⟨i, j, l, hij, hil, hjl, hbig⟩ := L12d hf hrp
  exact L12e (c := c) (s := s) hn hxy.1 (hw.2.2.2 i j l hij hil hjl) hbig

end Decomp

open Decomp in
theorem main_proof : ∃ N₀ : ℕ, ∀ n ≥ N₀, n % 6 = 1 →
    ∀ c : Sym2 (Fin n) → Fin 6, Balanced c → ∃ f : Fin 6 → Fin n, RainbowC6 c f := by
  obtain ⟨a, ha, M, hM⟩ := L12
  let e : ℝ := min (a / 100) (1 / 10000000000)
  have he : Tiny e := ⟨lt_min (by positivity) (by norm_num), min_le_right _ _⟩
  obtain ⟨N, hN⟩ := L1 e he.1
  refine ⟨max (max N M) 10000000000, ?_⟩
  intro n hn hr c hb
  obtain ⟨hnm, hn'⟩ := max_le_iff.mp hn
  obtain ⟨hnN, hnM⟩ := max_le_iff.mp hnm
  by_contra hno
  obtain ⟨S, k, hm, hx⟩ := hN n hnN hr c hb hno
  have hf := L2 hm
  obtain ⟨hg, hl⟩ := L3 (c := c) he hm hf
  have ho := L4 hn' hr hb he hx hf hg
  obtain ⟨s, hs, hc⟩ := L5 hx hf hl ho
  obtain ⟨H, hd⟩ := L6 hn' hr hb he hx hf hl hc
  have ht := L7 hn' hr hb he hx hm hf hl hs hc hd
  have hk : Tiny k := ⟨hx.scales.1, hx.scales.2.trans he.2⟩
  have hnb := L8 hn' hb hk hd ht
  obtain ⟨B, hB, hfew⟩ := L10 hn' hk hd (L9 hn' hr hb hk hs hd ht hnb)
  obtain ⟨x, y, hxy⟩ := L11 hr hb hs hB
  have hka : 100 * k ≤ a := by
    have hke := hx.scales.2.trans (show e ≤ a / 100 from min_le_left _ _)
    linarith
  have hsmall : Few c s B a :=
    fun z => (hfew z).trans (mul_le_mul_of_nonneg_right hka (Nat.cast_nonneg n))
  exact hno (hM n hnM hr c hb s B hB hsmall x y hxy)

end OMA.S_erdos_811
theorem OMA.solution : type_of% @OMA.S_erdos_811.main := OMA.S_erdos_811.main_proof
