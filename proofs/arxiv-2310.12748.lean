import OMAStatements.S_arxiv_2310_12748
import Mathlib

/-!
# A counterexample to the self-extension question of arXiv 2310.12748

Counterexample to Question M of arXiv 2310.12748 (Boehmler, Erdmann, Klasz, Marczinzik).
p = 5, K = ZMod 5, G = (C5 x C5) semidirect C4 of order 100, h acting by x -> x^2,
M = K^2 with a -> 1, b -> [[1,0],[1,1]], h -> diag(1,2).
End(M) = K, Ext^1(M,M) /= 0 (non-split self-extension E), Ext^3(M,M) = 0.

Encoding.  G is the group Aff of affine maps x -> u x + v of the plane Pt = F5 x F5;
an element is (v1, v2, u) with u a unit, a = (1,0,1), b = (0,1,1), h = (0,0,2).
Modules are Representation.asModule of explicit representations, packed with ModuleCat.of.
P_ws is the space of functions Fin m -> Pt -> F5 with (g F) k x = u^(ws k) * F k (g^-1 x),
the direct sum of the modules induced from the characters u -> u^(ws k) of H = {(0,0,u)}.
The differentials are block matrices of Kronecker products of 5 x 5 circulants; exactness
comes from an explicit F5-linear contracting homotopy (blocks of Kronecker products too), so
every matrix fact is a 5 x 5 fact.

The theorem not_main (section 14) proves the negation of the official statement, whose type
is taken by type_of% from the imported statement module; the last theorem of the file restates
it in the form the checker expects.
-/

namespace Disproof2310

open CategoryTheory
open scoped Kronecker

universe u v w

noncomputable section

/-! ## 1. The field F5 and the group Aff = (C5 x C5) semidirect C4 -/

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

abbrev F5 : Type := ZMod 5

/-- The affine map x -> u x + (v1, v2) of the plane F5 x F5. -/
structure Aff : Type where
  v1 : F5
  v2 : F5
  u : F5ˣ

instance : Mul Aff :=
  ⟨fun g h => ⟨g.v1 + (g.u : F5) * h.v1, g.v2 + (g.u : F5) * h.v2, g.u * h.u⟩⟩

instance : One Aff := ⟨⟨0, 0, 1⟩⟩

instance : Inv Aff :=
  ⟨fun g => ⟨-(((g.u⁻¹ : F5ˣ) : F5) * g.v1), -(((g.u⁻¹ : F5ˣ) : F5) * g.v2), g.u⁻¹⟩⟩

@[simp] theorem mul_v1 (g h : Aff) : (g * h).v1 = g.v1 + (g.u : F5) * h.v1 := by
  rfl

@[simp] theorem mul_v2 (g h : Aff) : (g * h).v2 = g.v2 + (g.u : F5) * h.v2 := by
  rfl

@[simp] theorem mul_u (g h : Aff) : (g * h).u = g.u * h.u := by
  rfl

@[simp] theorem one_v1 : (1 : Aff).v1 = 0 := by
  rfl

@[simp] theorem one_v2 : (1 : Aff).v2 = 0 := by
  rfl

@[simp] theorem one_u : (1 : Aff).u = 1 := by
  rfl

@[simp] theorem inv_v1 (g : Aff) : g⁻¹.v1 = -(((g.u⁻¹ : F5ˣ) : F5) * g.v1) := by
  rfl

@[simp] theorem inv_v2 (g : Aff) : g⁻¹.v2 = -(((g.u⁻¹ : F5ˣ) : F5) * g.v2) := by
  rfl

@[simp] theorem inv_u (g : Aff) : g⁻¹.u = g.u⁻¹ := by
  rfl

theorem aff_ext {g h : Aff} (h1 : g.v1 = h.v1) (h2 : g.v2 = h.v2) (h3 : g.u = h.u) :
    g = h := by
  cases g
  cases h
  simp only [Aff.mk.injEq]
  exact ⟨h1, h2, h3⟩

theorem pa_mul_assoc (a b c : Aff) : a * b * c = a * (b * c) := by
  apply aff_ext
  · simp only [mul_v1, mul_u, Units.val_mul]
    ring
  · simp only [mul_v2, mul_u, Units.val_mul]
    ring
  · simp only [mul_u, mul_assoc]

theorem pa_one_mul (a : Aff) : 1 * a = a := by
  apply aff_ext
  · simp
  · simp
  · simp

theorem pa_mul_one (a : Aff) : a * 1 = a := by
  apply aff_ext
  · simp
  · simp
  · simp

theorem pa_inv_mul_cancel (a : Aff) : a⁻¹ * a = 1 := by
  apply aff_ext
  · simp only [mul_v1, inv_v1, inv_u, one_v1, neg_add_cancel]
  · simp only [mul_v2, inv_v2, inv_u, one_v2, neg_add_cancel]
  · simp

instance : Group Aff where
  mul_assoc := by
    exact pa_mul_assoc
  one_mul := by
    exact pa_one_mul
  mul_one := by
    exact pa_mul_one
  inv_mul_cancel := by
    exact pa_inv_mul_cancel

def affEquiv : Aff ≃ F5 × F5 × F5ˣ where
  toFun g := (g.v1, g.v2, g.u)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv := by
    intro g
    rfl
  right_inv := by
    intro x
    rfl

instance : Finite Aff := Finite.of_equiv _ affEquiv.symm

/-! ## 2. The plane, the action, special elements -/

abbrev Pt : Type := F5 × F5

theorem pa_one_smul_raw (x : Pt) :
    (((1 : Aff).u : F5) * x.1 + (1 : Aff).v1, ((1 : Aff).u : F5) * x.2 + (1 : Aff).v2) = x := by
  simp

theorem pa_mul_smul_raw (g h : Aff) (x : Pt) :
    (((g * h).u : F5) * x.1 + (g * h).v1, ((g * h).u : F5) * x.2 + (g * h).v2) =
      ((g.u : F5) * ((h.u : F5) * x.1 + h.v1) + g.v1,
        (g.u : F5) * ((h.u : F5) * x.2 + h.v2) + g.v2) := by
  simp only [mul_u, mul_v1, mul_v2, Units.val_mul, Prod.mk.injEq]
  constructor <;> ring

instance : MulAction Aff Pt where
  smul g x := ((g.u : F5) * x.1 + g.v1, (g.u : F5) * x.2 + g.v2)
  one_smul := by
    intro x
    exact pa_one_smul_raw x
  mul_smul := by
    intro g h x
    exact pa_mul_smul_raw g h x

@[simp] theorem smul_pt (g : Aff) (x : Pt) :
    g • x = ((g.u : F5) * x.1 + g.v1, (g.u : F5) * x.2 + g.v2) := by
  rfl

/-- Translation by x. -/
def tr (x : Pt) : Aff := ⟨x.1, x.2, 1⟩

/-- The complement H = {hU t}. -/
def hU (t : F5ˣ) : Aff := ⟨0, 0, t⟩

def two : F5ˣ := ⟨2, 3, by decide, by decide⟩

def ga : Aff := ⟨1, 0, 1⟩

def gb : Aff := ⟨0, 1, 1⟩

def gh : Aff := hU two

theorem hU_mul (s t : F5ˣ) : hU s * hU t = hU (s * t) := by
  apply aff_ext
  · simp [hU]
  · simp [hU]
  · simp [hU]

theorem mul_tr (g : Aff) (y : Pt) : g * tr y = tr (g • y) * hU g.u := by
  apply aff_ext
  · simp only [tr, hU, mul_v1, smul_pt, mul_zero, add_zero]
    ring
  · simp only [tr, hU, mul_v2, smul_pt, mul_zero, add_zero]
    ring
  · simp only [tr, hU, mul_u, mul_one, one_mul]

theorem tr_zero : tr 0 = 1 := by
  rfl

theorem tr_inv_smul (x y : Pt) : (tr x)⁻¹ • y = y - x := by
  rw [smul_pt]
  simp only [inv_u, inv_v1, inv_v2, tr, inv_one, Units.val_one, one_mul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub]
    ring
  · simp only [Prod.snd_sub]
    ring

theorem hU_inv_smul (t : F5ˣ) (y : Pt) :
    (hU t)⁻¹ • y = (((t⁻¹ : F5ˣ) : F5) * y.1, ((t⁻¹ : F5ˣ) : F5) * y.2) := by
  rw [smul_pt]
  simp only [inv_u, inv_v1, inv_v2, hU, mul_zero, neg_zero, add_zero]

theorem pa_upow4 (t : F5ˣ) : (t : F5) ^ 4 = 1 := by
  have h : t ^ 4 = 1 := ZMod.units_pow_card_sub_one_eq_one 5 t
  rw [← Units.val_pow_eq_pow_val, h, Units.val_one]

theorem pa_upow_mod (t : F5ˣ) (n : ℕ) : (t : F5) ^ n = (t : F5) ^ (n % 4) := by
  calc (t : F5) ^ n = (t : F5) ^ (n % 4 + 4 * (n / 4)) := by rw [Nat.mod_add_div]
    _ = (t : F5) ^ (n % 4) := by rw [pow_add, pow_mul, pa_upow4, one_pow, mul_one]

/-- Fermat: u^4 = 1 for every unit u of F5. -/
theorem upow_eq (t : F5ˣ) {n m : ℕ} (h : n % 4 = m % 4) : (t : F5) ^ n = (t : F5) ^ m := by
  rw [pa_upow_mod t n, pa_upow_mod t m, h]

/-! ## 3. The representations M, E and P_ws -/

def rhoMlin (g : Aff) : (Fin 2 → F5) →ₗ[F5] (Fin 2 → F5) where
  toFun x := ![x 0, g.v2 * x 0 + (g.u : F5) * x 1]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp
    ring
  map_smul' := by
    intro c x
    funext i
    fin_cases i <;> simp
    ring

theorem pa_end_one_apply {V : Type} [AddCommMonoid V] [Module F5 V] (x : V) :
    (1 : Module.End F5 V) x = x := rfl

theorem pa_end_mul_apply {V : Type} [AddCommMonoid V] [Module F5 V] (f g : Module.End F5 V)
    (x : V) : (f * g) x = f (g x) := rfl

theorem pa_rhoMlin_apply (g : Aff) (x : Fin 2 → F5) :
    rhoMlin g x = ![x 0, g.v2 * x 0 + (g.u : F5) * x 1] := rfl

/-- M: a -> 1, b -> [[1,0],[1,1]], h -> diag(1,2); top S_0 = span e0 mod socle, socle S_1. -/
def rhoM : Representation F5 Aff (Fin 2 → F5) where
  toFun := rhoMlin
  map_one' := by
    refine LinearMap.ext fun x => ?_
    funext i
    fin_cases i <;> simp [pa_rhoMlin_apply]
  map_mul' := by
    intro g h
    refine LinearMap.ext fun x => ?_
    funext i
    fin_cases i <;> simp [pa_rhoMlin_apply]
    ring

@[simp] theorem rhoM_apply (g : Aff) (x : Fin 2 → F5) :
    rhoM g x = ![x 0, g.v2 * x 0 + (g.u : F5) * x 1] := by
  rfl

def rhoElin (g : Aff) : (Fin 4 → F5) →ₗ[F5] (Fin 4 → F5) where
  toFun x := ![x 0, g.v2 * x 0 + (g.u : F5) * x 1, x 2,
    g.v1 * x 0 + g.v2 * x 2 + (g.u : F5) * x 3]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro c x
    funext i
    fin_cases i <;> simp <;> ring

theorem pa_rhoElin_apply (g : Aff) (x : Fin 4 → F5) :
    rhoElin g x = ![x 0, g.v2 * x 0 + (g.u : F5) * x 1, x 2,
      g.v1 * x 0 + g.v2 * x 2 + (g.u : F5) * x 3] := rfl

/-- E: the non-split self-extension 0 -> M -> E -> M -> 0 with cocycle v1. -/
def rhoE : Representation F5 Aff (Fin 4 → F5) where
  toFun := rhoElin
  map_one' := by
    refine LinearMap.ext fun x => ?_
    funext i
    fin_cases i <;> simp [pa_rhoElin_apply]
  map_mul' := by
    intro g h
    refine LinearMap.ext fun x => ?_
    funext i
    fin_cases i <;> simp [pa_rhoElin_apply] <;> ring

@[simp] theorem rhoE_apply (g : Aff) (x : Fin 4 → F5) :
    rhoE g x = ![x 0, g.v2 * x 0 + (g.u : F5) * x 1, x 2,
      g.v1 * x 0 + g.v2 * x 2 + (g.u : F5) * x 3] := by
  rfl

/-- The twisted translation action on functions on the plane. -/
def tw (w : ℕ) (g : Aff) (F : Pt → F5) : Pt → F5 := fun x => (g.u : F5) ^ w * F (g⁻¹ • x)

def rhoPlin {m : ℕ} (ws : Fin m → ℕ) (g : Aff) :
    (Fin m → Pt → F5) →ₗ[F5] (Fin m → Pt → F5) where
  toFun F k := tw (ws k) g (F k)
  map_add' := by
    intro F G
    funext k x
    simp only [tw, Pi.add_apply, mul_add]
  map_smul' := by
    intro c F
    funext k x
    simp only [tw, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem pa_rhoPlin_apply {m : ℕ} (ws : Fin m → ℕ) (g : Aff) (F : Fin m → Pt → F5)
    (k : Fin m) : rhoPlin ws g F k = tw (ws k) g (F k) := rfl

/-- P_ws: component k is induced from the character u -> u^(ws k) of H. -/
def rhoP {m : ℕ} (ws : Fin m → ℕ) : Representation F5 Aff (Fin m → Pt → F5) where
  toFun := rhoPlin ws
  map_one' := by
    refine LinearMap.ext fun F => ?_
    funext k x
    simp only [pa_rhoPlin_apply, pa_end_one_apply, tw, one_u, Units.val_one, one_pow,
      one_mul, inv_one, one_smul]
  map_mul' := by
    intro g h
    refine LinearMap.ext fun F => ?_
    funext k x
    simp only [pa_rhoPlin_apply, pa_end_mul_apply, tw, mul_inv_rev, mul_smul, mul_u,
      Units.val_mul, mul_pow]
    ring

@[simp] theorem rhoP_apply {m : ℕ} (ws : Fin m → ℕ) (g : Aff) (F : Fin m → Pt → F5)
    (k : Fin m) : rhoP ws g F k = tw (ws k) g (F k) := by
  rfl

/-- Weights of the summands of P0, P1, P2, P3 (component c of degree k has
X-degree c and Y-degree k - c). -/
def w0 : Fin 1 → ℕ := ![0]

def w1 : Fin 2 → ℕ := ![2, 1]

def w2 : Fin 3 → ℕ := ![1, 3, 1]

def w3 : Fin 4 → ℕ := ![3, 2, 3, 2]

/-! ## 4. The KG-modules -/

abbrev KG : Type := MonoidAlgebra F5 Aff

abbrev Mmod : ModuleCat.{0} KG := ModuleCat.of KG rhoM.asModule

abbrev Emod : ModuleCat.{0} KG := ModuleCat.of KG rhoE.asModule

abbrev PMod {m : ℕ} (ws : Fin m → ℕ) : ModuleCat.{0} KG := ModuleCat.of KG (rhoP ws).asModule

/-- A G-equivariant F5-linear map gives a morphism of KG-modules. -/
def repHom {V W : Type} [AddCommGroup V] [Module F5 V] [AddCommGroup W] [Module F5 W]
    (ρ : Representation F5 Aff V) (τ : Representation F5 Aff W) (f : V →ₗ[F5] W)
    (hf : ∀ (g : Aff) (x : V), f (ρ g x) = τ g (f x)) :
    ModuleCat.of KG ρ.asModule ⟶ ModuleCat.of KG τ.asModule :=
  ModuleCat.ofHom
    { toFun := fun x => τ.asModuleEquiv.symm (f (ρ.asModuleEquiv x))
      map_add' := by
        intro x y
        simp only [map_add]
      map_smul' := by
        intro r x
        simp only [RingHom.id_apply]
        apply τ.asModuleEquiv.injective
        rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
          Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
        induction r using MonoidAlgebra.induction_linear
        · simp
        · rename_i a b ha hb
          simp only [map_add, LinearMap.add_apply, ha, hb]
        · rename_i g c
          simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul,
            hf] }

@[simp] theorem repHom_apply {V W : Type} [AddCommGroup V] [Module F5 V] [AddCommGroup W]
    [Module F5 W] (ρ : Representation F5 Aff V) (τ : Representation F5 Aff W)
    (f : V →ₗ[F5] W) (hf : ∀ (g : Aff) (x : V), f (ρ g x) = τ g (f x)) (x : ρ.asModule) :
    (repHom ρ τ f hf).hom x = τ.asModuleEquiv.symm (f (ρ.asModuleEquiv x)) := by
  rfl

/-! ## 5. M is indecomposable: its idempotent endomorphisms are 0 and 1 -/

theorem indecomposable_of_idempotents {C : Type u} [Category.{v} C] [Preadditive C]
    [Limits.HasBinaryBiproducts C] (X : C) (h0 : ¬ Limits.IsZero X)
    (hid : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : Indecomposable X := by
  have core : ∀ (Y Z : C), Iso X (Limits.biprod Y Z) → Limits.IsZero Y ∨ Limits.IsZero Z := by
    intro Y Z i
    have he : (i.hom ≫ Limits.biprod.fst ≫ Limits.biprod.inl ≫ i.inv) ≫
        (i.hom ≫ Limits.biprod.fst ≫ Limits.biprod.inl ≫ i.inv) =
        i.hom ≫ Limits.biprod.fst ≫ Limits.biprod.inl ≫ i.inv := by
      simp
    rcases hid _ he with h | h
    · left
      rw [Limits.IsZero.iff_id_eq_zero]
      have h2 := congrArg
        (fun e => Limits.biprod.inl ≫ i.inv ≫ e ≫ i.hom ≫ Limits.biprod.fst) h
      simpa using h2
    · right
      rw [Limits.IsZero.iff_id_eq_zero]
      have h2 := congrArg
        (fun e => Limits.biprod.inr ≫ i.inv ≫ e ≫ i.hom ≫ Limits.biprod.snd) h
      simpa using h2.symm
  exact ⟨h0, fun Y Z i => core Y Z i⟩

def e0 : Fin 2 → F5 := ![1, 0]

theorem Mmod_finite : Module.Finite KG Mmod := by
  have : Module.Finite F5 rhoM.asModule := Module.Finite.equiv rhoM.asModuleEquiv.symm
  have : IsScalarTower F5 KG rhoM.asModule := by
    constructor
    intro c r x
    apply rhoM.asModuleEquiv.injective
    simp only [Representation.asModuleEquiv_map_smul, map_smul, LinearMap.smul_apply]
  exact Module.Finite.of_restrictScalars_finite F5 KG rhoM.asModule

theorem Mmod_ne_zero : ¬ Limits.IsZero Mmod := by
  intro h
  have h1 := congrArg
    (fun φ : Mmod ⟶ Mmod => rhoM.asModuleEquiv (φ.hom (rhoM.asModuleEquiv.symm e0)) 0)
    ((Limits.IsZero.iff_id_eq_zero Mmod).mp h)
  simp [e0, ModuleCat.hom_id, ModuleCat.hom_zero] at h1

theorem pa_endo_comm (f : Mmod ⟶ Mmod) (g : Aff) (v : Fin 2 → F5) :
    rhoM.asModuleEquiv (f.hom (rhoM.asModuleEquiv.symm (rhoM g v))) =
      rhoM g (rhoM.asModuleEquiv (f.hom (rhoM.asModuleEquiv.symm v))) := by
  rw [Representation.asModuleEquiv_symm_map_rho, map_smul,
    Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply,
    Representation.asAlgebraHom_single, one_smul]

theorem pa_endo_smul (f : Mmod ⟶ Mmod) (c : F5) (v : Fin 2 → F5) :
    rhoM.asModuleEquiv (f.hom (rhoM.asModuleEquiv.symm (c • v))) =
      c • rhoM.asModuleEquiv (f.hom (rhoM.asModuleEquiv.symm v)) := by
  have e1 : rhoM.asModuleEquiv.symm (c • v) =
      MonoidAlgebra.single (1 : Aff) c • rhoM.asModuleEquiv.symm v := by
    apply rhoM.asModuleEquiv.injective
    rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
      Representation.asAlgebraHom_single, map_one, LinearEquiv.apply_symm_apply]
    rfl
  rw [e1, map_smul, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
    map_one]
  rfl

theorem pa_endo_add (f : Mmod ⟶ Mmod) (v w : Fin 2 → F5) :
    rhoM.asModuleEquiv (f.hom (rhoM.asModuleEquiv.symm (v + w))) =
      rhoM.asModuleEquiv (f.hom (rhoM.asModuleEquiv.symm v)) +
        rhoM.asModuleEquiv (f.hom (rhoM.asModuleEquiv.symm w)) := by
  simp only [map_add]

theorem pa_fin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by
  decide

theorem pa_vec_decomp (v : Fin 2 → F5) : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
  funext i
  rcases pa_fin2 i with rfl | rfl <;> simp

theorem pa_vec_gh0 : rhoM gh ![1, 0] = ![1, 0] := by
  funext i
  rcases pa_fin2 i with rfl | rfl <;> simp [gh, hU, two]

theorem pa_vec_gh1 : rhoM gh ![0, 1] = (2 : F5) • ![0, 1] := by
  funext i
  rcases pa_fin2 i with rfl | rfl <;> simp [gh, hU, two]

theorem pa_vec_gb0 : rhoM gb ![1, 0] = ![1, 0] + ![0, 1] := by
  funext i
  rcases pa_fin2 i with rfl | rfl <;> simp [gb]

theorem pa_gh_v2 : gh.v2 = 0 := rfl

theorem pa_gh_u : (gh.u : F5) = 2 := rfl

theorem pa_gb_v2 : gb.v2 = 1 := rfl

theorem pa_gb_u : (gb.u : F5) = 1 := rfl

theorem pa_idem_F5 : ∀ c : F5, c * c = c → c = 0 ∨ c = 1 := by
  decide

/-- Commuting with gh = diag(1,2) forces diagonal; commuting with gb forces scalar. -/
theorem Mmod_endo_scalar (f : Mmod ⟶ Mmod) :
    ∃ c : F5, ∀ x : rhoM.asModule,
      rhoM.asModuleEquiv (f.hom x) = c • rhoM.asModuleEquiv x := by
  obtain ⟨A, hA⟩ : ∃ A : Fin 2 → F5,
      rhoM.asModuleEquiv (f.hom (rhoM.asModuleEquiv.symm ![1, 0])) = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 2 → F5,
      rhoM.asModuleEquiv (f.hom (rhoM.asModuleEquiv.symm ![0, 1])) = B := ⟨_, rfl⟩
  have h1 := pa_endo_comm f gh ![1, 0]
  have h2 := pa_endo_comm f gh ![0, 1]
  have h3 := pa_endo_comm f gb ![1, 0]
  rw [pa_vec_gh0, hA] at h1
  rw [pa_vec_gh1, pa_endo_smul, hB] at h2
  rw [pa_vec_gb0, pa_endo_add, hA, hB] at h3
  have a1 : A 1 = 0 := by
    have h := congrFun h1 1
    rw [rhoM_apply] at h
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [pa_gh_v2, pa_gh_u] at h
    linear_combination -h
  have b0 : B 0 = 0 := by
    have h := congrFun h2 0
    rw [rhoM_apply] at h
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h
    linear_combination h
  have b1 : B 1 = A 0 := by
    have h := congrFun h3 1
    rw [rhoM_apply] at h
    simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [pa_gb_v2, pa_gb_u] at h
    linear_combination h
  have key : ∀ v : Fin 2 → F5,
      rhoM.asModuleEquiv (f.hom (rhoM.asModuleEquiv.symm v)) = A 0 • v := by
    intro v
    rw [pa_vec_decomp v, pa_endo_add, pa_endo_smul, pa_endo_smul, hA, hB]
    funext i
    rcases pa_fin2 i with rfl | rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      linear_combination (v 1) * b0
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination (v 0) * a1 + (v 1) * b1
  refine ⟨A 0, fun x => ?_⟩
  have hx := key (rhoM.asModuleEquiv x)
  rwa [LinearEquiv.symm_apply_apply] at hx

theorem Mmod_idem (e : Mmod ⟶ Mmod) (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 Mmod := by
  obtain ⟨c, hc⟩ := Mmod_endo_scalar e
  have hcc : c * c = c := by
    have h1 := congrArg (fun φ : Mmod ⟶ Mmod =>
      rhoM.asModuleEquiv (φ.hom (rhoM.asModuleEquiv.symm e0)) 0) he
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hc, LinearEquiv.apply_symm_apply,
      Pi.smul_apply, smul_eq_mul, e0, Matrix.cons_val_zero, mul_one] at h1
    exact h1
  rcases pa_idem_F5 c hcc with rfl | rfl
  · left
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply rhoM.asModuleEquiv.injective
    rw [hc x]
    simp
  · right
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply rhoM.asModuleEquiv.injective
    rw [hc x]
    simp

theorem Mmod_indecomposable : Indecomposable Mmod := by
  exact indecomposable_of_idempotents Mmod Mmod_ne_zero Mmod_idem

/-! ## 6. The non-split self-extension E, so Ext^1(M,M) /= 0 -/

def iotaLin : (Fin 2 → F5) →ₗ[F5] (Fin 4 → F5) where
  toFun m := ![0, 0, m 0, m 1]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp
  map_smul' := by
    intro c x
    funext i
    fin_cases i <;> simp

def piLin : (Fin 4 → F5) →ₗ[F5] (Fin 2 → F5) where
  toFun x := ![x 0, x 1]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp
  map_smul' := by
    intro c x
    funext i
    fin_cases i <;> simp

theorem pb_iotaLin_apply (m : Fin 2 → F5) : iotaLin m = ![0, 0, m 0, m 1] := rfl

theorem pb_piLin_apply (x : Fin 4 → F5) : piLin x = ![x 0, x 1] := rfl

theorem iotaLin_comm (g : Aff) (m : Fin 2 → F5) : iotaLin (rhoM g m) = rhoE g (iotaLin m) := by
  rw [pb_iotaLin_apply, pb_iotaLin_apply, rhoM_apply, rhoE_apply]
  funext i
  fin_cases i <;> simp

theorem piLin_comm (g : Aff) (x : Fin 4 → F5) : piLin (rhoE g x) = rhoM g (piLin x) := by
  rw [pb_piLin_apply, pb_piLin_apply, rhoM_apply, rhoE_apply]
  funext i
  fin_cases i <;> simp

theorem pb_pi_iota (m : Fin 2 → F5) : piLin (iotaLin m) = 0 := by
  rw [pb_iotaLin_apply, pb_piLin_apply]
  funext i
  fin_cases i <;> simp

/-- KG acts through the representation: single g c acts as c times rho g. -/
theorem pb_smul {V : Type} [AddCommGroup V] [Module F5 V] (ρ : Representation F5 Aff V)
    (g : Aff) (c : F5) (x : ρ.asModule) :
    ρ.asModuleEquiv (MonoidAlgebra.single g c • x) = c • ρ g (ρ.asModuleEquiv x) := by
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
    LinearMap.smul_apply]

def iotaE : Mmod ⟶ Emod := repHom rhoM rhoE iotaLin iotaLin_comm

def piE : Emod ⟶ Mmod := repHom rhoE rhoM piLin piLin_comm

theorem pb_iotaE_apply (x : rhoM.asModule) :
    rhoE.asModuleEquiv (iotaE.hom x) = iotaLin (rhoM.asModuleEquiv x) := by
  rw [iotaE, repHom_apply, LinearEquiv.apply_symm_apply]

theorem pb_piE_apply (x : rhoE.asModule) :
    rhoM.asModuleEquiv (piE.hom x) = piLin (rhoE.asModuleEquiv x) := by
  rw [piE, repHom_apply, LinearEquiv.apply_symm_apply]

theorem pb_piE_iotaE (x : rhoM.asModule) : piE.hom (iotaE.hom x) = 0 := by
  apply rhoM.asModuleEquiv.injective
  rw [pb_piE_apply, pb_iotaE_apply, pb_pi_iota, map_zero]

theorem iota_pi : iotaE ≫ piE = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact pb_piE_iotaE x

abbrev SE : ShortComplex (ModuleCat.{0} KG) := ShortComplex.mk iotaE piE iota_pi

theorem SE_shortExact : SE.ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro y
    constructor
    · intro hy
      change piE.hom y = 0 at hy
      have hy' : piLin (rhoE.asModuleEquiv y) = 0 := by
        rw [← pb_piE_apply, hy, map_zero]
      refine ⟨rhoM.asModuleEquiv.symm ![rhoE.asModuleEquiv y 2, rhoE.asModuleEquiv y 3], ?_⟩
      change iotaE.hom _ = y
      apply rhoE.asModuleEquiv.injective
      rw [pb_iotaE_apply, LinearEquiv.apply_symm_apply]
      have h0 : rhoE.asModuleEquiv y 0 = 0 := congrFun hy' 0
      have h1 : rhoE.asModuleEquiv y 1 = 0 := congrFun hy' 1
      funext i
      fin_cases i
      · exact h0.symm
      · exact h1.symm
      · rfl
      · rfl
    · rintro ⟨x, rfl⟩
      exact pb_piE_iotaE x
  · intro a b hab
    change iotaE.hom a = iotaE.hom b at hab
    have h := congrArg rhoE.asModuleEquiv hab
    rw [pb_iotaE_apply, pb_iotaE_apply] at h
    apply rhoM.asModuleEquiv.injective
    have h2 : rhoM.asModuleEquiv a 0 = rhoM.asModuleEquiv b 0 := congrFun h 2
    have h3 : rhoM.asModuleEquiv a 1 = rhoM.asModuleEquiv b 1 := congrFun h 3
    funext i
    fin_cases i
    · exact h2
    · exact h3
  · intro y
    refine ⟨rhoE.asModuleEquiv.symm ![rhoM.asModuleEquiv y 0, rhoM.asModuleEquiv y 1, 0, 0], ?_⟩
    change piE.hom _ = y
    apply rhoM.asModuleEquiv.injective
    rw [pb_piE_apply, LinearEquiv.apply_symm_apply]
    funext i
    fin_cases i
    · rfl
    · rfl

/-- ga fixes e0 in M but fixes no lift of e0 in E. -/
theorem SE_nonsplit (s : Mmod ⟶ Emod) : s ≫ piE ≠ 𝟙 Mmod := by
  intro hs
  obtain ⟨m0, hm0⟩ : ∃ m0 : rhoM.asModule, rhoM.asModuleEquiv m0 = e0 :=
    ⟨rhoM.asModuleEquiv.symm e0, LinearEquiv.apply_symm_apply _ _⟩
  have hfix : MonoidAlgebra.single ga (1 : F5) • m0 = m0 := by
    apply rhoM.asModuleEquiv.injective
    rw [pb_smul, one_smul, hm0, rhoM_apply]
    funext i
    fin_cases i <;> simp [e0, ga]
  have h1 : piE.hom (s.hom m0) = m0 := by
    have h := congrArg ModuleCat.Hom.hom hs
    rw [ModuleCat.hom_comp, ModuleCat.hom_id] at h
    exact LinearMap.congr_fun h m0
  have hpi : piLin (rhoE.asModuleEquiv (s.hom m0)) = e0 := by
    rw [← pb_piE_apply, h1, hm0]
  have key : rhoE.asModuleEquiv (s.hom m0) = rhoE ga (rhoE.asModuleEquiv (s.hom m0)) := by
    calc rhoE.asModuleEquiv (s.hom m0)
        = rhoE.asModuleEquiv (s.hom (MonoidAlgebra.single ga (1 : F5) • m0)) := by rw [hfix]
      _ = rhoE.asModuleEquiv (MonoidAlgebra.single ga (1 : F5) • s.hom m0) :=
          congrArg rhoE.asModuleEquiv (LinearMap.map_smul s.hom _ m0)
      _ = (1 : F5) • rhoE ga (rhoE.asModuleEquiv (s.hom m0)) := pb_smul rhoE ga 1 _
      _ = rhoE ga (rhoE.asModuleEquiv (s.hom m0)) := one_smul _ _
  have e3 : (rhoE.asModuleEquiv (s.hom m0)) 3 =
      1 * (rhoE.asModuleEquiv (s.hom m0)) 0 + 0 * (rhoE.asModuleEquiv (s.hom m0)) 2 +
      1 * (rhoE.asModuleEquiv (s.hom m0)) 3 := congrFun key 3
  have e0' : (rhoE.asModuleEquiv (s.hom m0)) 0 = 1 := congrFun hpi 0
  have hcontra : (1 : F5) = 0 := by linear_combination -e3 - e0'
  exact one_ne_zero hcontra

/-- extClass = 0 would give a section, by covariant_sequence_exact₃ with mk₀ (𝟙 M). -/
theorem ext1_nontrivial [HasExt.{1} (ModuleCat.{0} KG)] :
    Nontrivial (Abelian.Ext Mmod Mmod 1) := by
  refine ⟨⟨SE_shortExact.extClass, 0, ?_⟩⟩
  intro hz
  have hc : (Abelian.Ext.mk₀ (𝟙 Mmod)).comp SE_shortExact.extClass (zero_add 1) = 0 := by
    rw [Abelian.Ext.mk₀_id_comp]
    exact hz
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ Mmod SE_shortExact
    (Abelian.Ext.mk₀ (𝟙 Mmod)) (zero_add 1) hc
  obtain ⟨s, rfl⟩ := (Abelian.Ext.mk₀_bijective Mmod Emod).2 x₂
  rw [Abelian.Ext.mk₀_comp_mk₀] at hx₂
  exact SE_nonsplit s ((Abelian.Ext.mk₀_bijective Mmod Mmod).1 hx₂)

/-! ## 7. Projectivity of P_ws: average over H (|H| = 4 is a unit in F5) -/

def delta {m : ℕ} (k : Fin m) : Fin m → Pt → F5 := Pi.single k (Pi.single (0 : Pt) 1)

def dP {m : ℕ} (ws : Fin m → ℕ) (k : Fin m) : (rhoP ws).asModule :=
  (rhoP ws).asModuleEquiv.symm (delta k)

/-- n is a weight vector of weight w for the complement H. -/
def IsWt {N : Type} [AddCommGroup N] [Module KG N] (w : ℕ) (n : N) : Prop :=
  ∀ t : F5ˣ, MonoidAlgebra.single (hU t) (1 : F5) • n =
    MonoidAlgebra.single (1 : Aff) ((t : F5) ^ w) • n

/-- The idempotent of KH projecting onto weight w (4 = 1/4 in F5). -/
def avg (w : ℕ) : KG := ∑ t : F5ˣ, MonoidAlgebra.single (hU t) (4 * ((t⁻¹ : F5ˣ) : F5) ^ w)

theorem pb_avg_mul (w : ℕ) (t : F5ˣ) :
    MonoidAlgebra.single (hU t) (1 : F5) * avg w =
      MonoidAlgebra.single (1 : Aff) ((t : F5) ^ w) * avg w := by
  unfold avg
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [MonoidAlgebra.single_mul_single, hU_mul, one_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ (fun s => ?_)
  have ht : (t : F5) ^ w * ((t⁻¹ : F5ˣ) : F5) ^ w = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hc : (4 : F5) * ((s⁻¹ : F5ˣ) : F5) ^ w =
      (t : F5) ^ w * (4 * (((t * s)⁻¹ : F5ˣ) : F5) ^ w) := by
    rw [mul_inv_rev, Units.val_mul, mul_pow]
    linear_combination (-4 * ((s⁻¹ : F5ˣ) : F5) ^ w) * ht
  exact congrArg (MonoidAlgebra.single (hU (t * s))) hc

theorem avg_isWt (w : ℕ) {N : Type} [AddCommGroup N] [Module KG N] (n : N) :
    IsWt w (avg w • n) := by
  intro t
  rw [← mul_smul, ← mul_smul, pb_avg_mul]

theorem pb_single_mul_hU_smul (w : ℕ) {N : Type} [AddCommGroup N] [Module KG N] (n : N)
    (hn : IsWt w n) (a : Aff) (t : F5ˣ) (c : F5) :
    MonoidAlgebra.single (a * hU t) c • n = MonoidAlgebra.single a (c * (t : F5) ^ w) • n := by
  have h1 : MonoidAlgebra.single (a * hU t) c =
      MonoidAlgebra.single a c * MonoidAlgebra.single (hU t) (1 : F5) := by
    rw [MonoidAlgebra.single_mul_single, mul_one]
  rw [h1, mul_smul, hn t, ← mul_smul, MonoidAlgebra.single_mul_single, mul_one]

theorem pb_sum_single {ι : Type} (s : Finset ι) (c : ι → F5) :
    (∑ i ∈ s, MonoidAlgebra.single (1 : Aff) (c i) : KG) =
      MonoidAlgebra.single (1 : Aff) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MonoidAlgebra.single_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, MonoidAlgebra.single_add]

theorem pb_sum_four : (∑ _t : F5ˣ, (4 : F5)) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units]
  decide

theorem avg_fix (w : ℕ) {N : Type} [AddCommGroup N] [Module KG N] (n : N) (hn : IsWt w n) :
    avg w • n = n := by
  have h : ∀ t : F5ˣ, MonoidAlgebra.single (hU t) (4 * ((t⁻¹ : F5ˣ) : F5) ^ w) • n =
      MonoidAlgebra.single (1 : Aff) (4 : F5) • n := by
    intro t
    have h2 := pb_single_mul_hU_smul w n hn 1 t (4 * ((t⁻¹ : F5ˣ) : F5) ^ w)
    rw [one_mul, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one] at h2
    exact h2
  unfold avg
  rw [Finset.sum_smul, Finset.sum_congr rfl (fun t _ => h t), ← Finset.sum_smul, pb_sum_single,
    pb_sum_four, ← MonoidAlgebra.one_def]
  exact one_smul KG n

theorem dP_isWt {m : ℕ} (ws : Fin m → ℕ) (k : Fin m) : IsWt (ws k) (dP ws k) := by
  intro t
  apply (rhoP ws).asModuleEquiv.injective
  rw [pb_smul, pb_smul, one_smul, map_one]
  unfold dP
  rw [LinearEquiv.apply_symm_apply]
  funext j x
  show ((t : F5)) ^ ws j * delta k j ((hU t)⁻¹ • x) = (t : F5) ^ ws k * delta k j x
  rw [hU_inv_smul]
  have hiff : ((((t⁻¹ : F5ˣ) : F5) * x.1, ((t⁻¹ : F5ˣ) : F5) * x.2) : Pt) = 0 ↔ x = 0 := by
    constructor
    · intro h
      have hu : ((t⁻¹ : F5ˣ) : F5) ≠ 0 := Units.ne_zero _
      have h1 : ((t⁻¹ : F5ˣ) : F5) * x.1 = 0 := congrArg Prod.fst h
      have h2 : ((t⁻¹ : F5ˣ) : F5) * x.2 = 0 := congrArg Prod.snd h
      exact Prod.ext ((mul_eq_zero.1 h1).resolve_left hu) ((mul_eq_zero.1 h2).resolve_left hu)
    · intro h
      subst h
      exact Prod.ext (mul_zero _) (mul_zero _)
  by_cases hj : j = k
  · subst hj
    simp only [delta, Pi.single_eq_same]
    by_cases hx : x = 0
    · rw [hiff.2 hx, hx]
    · have hy : ((((t⁻¹ : F5ˣ) : F5) * x.1, ((t⁻¹ : F5ˣ) : F5) * x.2) : Pt) ≠ 0 :=
        fun h => hx (hiff.1 h)
      rw [Pi.single_apply, Pi.single_apply, if_neg hy, if_neg hx]
  · have h0 : delta k j = 0 := by
      rw [delta, Pi.single_apply, if_neg hj]
    rw [h0]
    simp only [Pi.zero_apply, mul_zero]

theorem hom_isWt {X Y : ModuleCat.{0} KG} (f : X ⟶ Y) (w : ℕ) (x : X) (hx : IsWt w x) :
    IsWt w (f.hom x) := by
  intro t
  rw [← LinearMap.map_smul, ← LinearMap.map_smul, hx t]

theorem pb_univ_add {m : ℕ} (ws : Fin m → ℕ) (N : ModuleCat.{0} KG) (n : Fin m → N)
    (F G : (rhoP ws).asModule) :
    (∑ k, ∑ x : Pt, MonoidAlgebra.single (tr x) ((rhoP ws).asModuleEquiv (F + G) k x) • n k) =
      (∑ k, ∑ x : Pt, MonoidAlgebra.single (tr x) ((rhoP ws).asModuleEquiv F k x) • n k) +
      ∑ k, ∑ x : Pt, MonoidAlgebra.single (tr x) ((rhoP ws).asModuleEquiv G k x) • n k := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_add, Pi.add_apply, Pi.add_apply, MonoidAlgebra.single_add, add_smul]

theorem pb_rhoP_smul_apply {m : ℕ} (ws : Fin m → ℕ) (g : Aff) (c : F5) (G : Fin m → Pt → F5)
    (k : Fin m) (x : Pt) :
    (c • rhoP ws g G) k x = c * G k (g⁻¹ • x) * (g.u : F5) ^ ws k := by
  show c * ((g.u : F5) ^ ws k * G k (g⁻¹ • x)) = _
  ring

theorem pb_univ_term {m : ℕ} (ws : Fin m → ℕ) (N : ModuleCat.{0} KG) (n : Fin m → N)
    (hn : ∀ k, IsWt (ws k) (n k)) (g : Aff) (c : F5) (G : Fin m → Pt → F5) (k : Fin m)
    (x : Pt) :
    MonoidAlgebra.single (tr x) ((c • rhoP ws g G) k x) • n k =
      MonoidAlgebra.single g c • MonoidAlgebra.single (tr (g⁻¹ • x)) (G k (g⁻¹ • x)) • n k := by
  rw [pb_rhoP_smul_apply, ← mul_smul, MonoidAlgebra.single_mul_single, mul_tr, smul_inv_smul,
    pb_single_mul_hU_smul (ws k) (n k) (hn k)]

theorem pb_univ_single {m : ℕ} (ws : Fin m → ℕ) (N : ModuleCat.{0} KG) (n : Fin m → N)
    (hn : ∀ k, IsWt (ws k) (n k)) (g : Aff) (c : F5) (F : (rhoP ws).asModule) :
    (∑ k, ∑ x : Pt, MonoidAlgebra.single (tr x)
        ((rhoP ws).asModuleEquiv (MonoidAlgebra.single g c • F) k x) • n k) =
      MonoidAlgebra.single g c •
        ∑ k, ∑ x : Pt, MonoidAlgebra.single (tr x) ((rhoP ws).asModuleEquiv F k x) • n k := by
  rw [pb_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun x => ?_)
  exact pb_univ_term ws N n hn g c ((rhoP ws).asModuleEquiv F) k x

theorem pb_univ_smul {m : ℕ} (ws : Fin m → ℕ) (N : ModuleCat.{0} KG) (n : Fin m → N)
    (hn : ∀ k, IsWt (ws k) (n k)) (r : KG) (F : (rhoP ws).asModule) :
    (∑ k, ∑ x : Pt, MonoidAlgebra.single (tr x) ((rhoP ws).asModuleEquiv (r • F) k x) • n k) =
      r • ∑ k, ∑ x : Pt, MonoidAlgebra.single (tr x) ((rhoP ws).asModuleEquiv F k x) • n k := by
  refine MonoidAlgebra.induction_linear r ?_ ?_ ?_
  · simp [MonoidAlgebra.single_zero]
  · intro a b ha hb
    rw [add_smul, add_smul, pb_univ_add, ha, hb]
  · intro g c
    exact pb_univ_single ws N n hn g c F

/-- The universal map P_ws -> N sending dP k to a weight vector n k of weight ws k. -/
def univ {m : ℕ} (ws : Fin m → ℕ) (N : ModuleCat.{0} KG) (n : Fin m → N)
    (hn : ∀ k, IsWt (ws k) (n k)) : PMod ws ⟶ N :=
  ModuleCat.ofHom
    { toFun := fun F => ∑ k, ∑ x : Pt,
        MonoidAlgebra.single (tr x) ((rhoP ws).asModuleEquiv F k x) • n k
      map_add' := by
        intro F G
        exact pb_univ_add ws N n F G
      map_smul' := by
        intro r F
        exact pb_univ_smul ws N n hn r F }

theorem univ_dP {m : ℕ} (ws : Fin m → ℕ) (N : ModuleCat.{0} KG) (n : Fin m → N)
    (hn : ∀ k, IsWt (ws k) (n k)) (k : Fin m) : (univ ws N n hn).hom (dP ws k) = n k := by
  show (∑ k', ∑ x : Pt,
      MonoidAlgebra.single (tr x) ((rhoP ws).asModuleEquiv (dP ws k) k' x) • n k') = n k
  have hd : (rhoP ws).asModuleEquiv (dP ws k) = delta k := LinearEquiv.apply_symm_apply _ _
  rw [hd, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · rw [Finset.sum_eq_single_of_mem (0 : Pt) (Finset.mem_univ _)]
    · rw [delta, Pi.single_eq_same, Pi.single_eq_same, tr_zero, ← MonoidAlgebra.one_def]
      exact one_smul KG (n k)
    · intro x _ hx
      rw [delta, Pi.single_eq_same, Pi.single_apply, if_neg hx, MonoidAlgebra.single_zero,
        zero_smul]
  · intro k' _ hk'
    have h0 : delta k k' = 0 := by
      rw [delta, Pi.single_apply, if_neg hk']
    simp [h0, MonoidAlgebra.single_zero]

theorem pb_rhoP_tr_delta {m : ℕ} (ws : Fin m → ℕ) (k j : Fin m) (x y : Pt) :
    rhoP ws (tr x) (delta k) j y = if j = k ∧ y = x then 1 else 0 := by
  show (((tr x).u : F5)) ^ ws j * delta k j ((tr x)⁻¹ • y) = _
  rw [tr_inv_smul]
  have hu : (((tr x).u : F5ˣ) : F5) = 1 := rfl
  rw [hu, one_pow, one_mul]
  by_cases hj : j = k
  · rw [hj, delta, Pi.single_eq_same, Pi.single_apply]
    by_cases hy : y = x
    · rw [hy]
      simp
    · have hyx : y - x ≠ 0 := sub_ne_zero.2 hy
      have hn : ¬(k = k ∧ y = x) := fun h => hy h.2
      rw [if_neg hyx, if_neg hn]
  · have hn : ¬(j = k ∧ y = x) := fun h => hj h.1
    rw [delta, Pi.single_apply, if_neg hj, if_neg hn, Pi.zero_apply]

theorem decomp_dP {m : ℕ} (ws : Fin m → ℕ) (F : (rhoP ws).asModule) :
    F = ∑ k, ∑ x : Pt,
      MonoidAlgebra.single (tr x) ((rhoP ws).asModuleEquiv F k x) • dP ws k := by
  apply (rhoP ws).asModuleEquiv.injective
  have hd : ∀ k, (rhoP ws).asModuleEquiv (dP ws k) = delta k :=
    fun k => LinearEquiv.apply_symm_apply _ _
  simp only [map_sum, pb_smul, hd]
  funext j y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pb_rhoP_tr_delta]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ y)]
    · simp
    · intro x _ hx
      have hn : ¬(j = j ∧ y = x) := fun h => hx h.2.symm
      rw [if_neg hn, mul_zero]
  · intro k _ hk
    refine Finset.sum_eq_zero (fun x _ => ?_)
    have hn : ¬(j = k ∧ y = x) := fun h => hk h.1.symm
    rw [if_neg hn, mul_zero]

theorem hom_ext_dP {m : ℕ} {ws : Fin m → ℕ} {N : ModuleCat.{0} KG} (f g : PMod ws ⟶ N)
    (h : ∀ k, f.hom (dP ws k) = g.hom (dP ws k)) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro F
  rw [decomp_dP ws F]
  simp only [map_sum, LinearMap.map_smul, h]

/-- Lift: choose preimages, average them to weight vectors, map by univ. -/
instance projective_PMod {m : ℕ} (ws : Fin m → ℕ) : Projective (PMod ws) where
  factors := by
    intro E X f e he
    have hs : Function.Surjective e.hom := (ModuleCat.epi_iff_surjective e).1 he
    choose a ha using fun k => hs (f.hom (dP ws k))
    refine ⟨univ ws E (fun k => avg (ws k) • a k) (fun k => avg_isWt (ws k) (a k)), ?_⟩
    apply hom_ext_dP
    intro k
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, univ_dP, LinearMap.map_smul, ha k]
    exact avg_fix (ws k) _ (hom_isWt f (ws k) (dP ws k) (dP_isWt ws k))

/-! ## 8. One-variable data: 5 x 5 matrices over F5 indexed by F5 -/

abbrev Mat5 : Type := Matrix F5 F5 F5

abbrev Mat25 : Type := Matrix Pt Pt F5

def ofTab (r : Fin 5 → Fin 5 → F5) : Mat5 :=
  Matrix.of fun z y => r ⟨ZMod.val z, ZMod.val_lt z⟩ ⟨ZMod.val y, ZMod.val_lt y⟩

/-- Kernels: X^k is convolution by vXk (X = a - 1 in the a-direction), Y the same in b. -/
def vOne : F5 → F5 := fun z => if z = 0 then 1 else 0

def vX1 : F5 → F5 := fun z => z ^ 3

def vX2 : F5 → F5 := fun z => 3 * z ^ 2

def vX3 : F5 → F5 := fun z => z

def vX4 : F5 → F5 := fun _ => 1

def vN2 : F5 → F5 := fun z => -(3 * z ^ 2)

def vN3 : F5 → F5 := fun z => -z

def I5 : Mat5 := Matrix.circulant vOne

def A1 : Mat5 := Matrix.circulant vX1

def A4 : Mat5 := Matrix.circulant vX4

def B2 : Mat5 := Matrix.circulant vX2

def B3 : Mat5 := Matrix.circulant vX3

def N2 : Mat5 := Matrix.circulant vN2

def N3 : Mat5 := Matrix.circulant vN3

def PiX : Mat5 := Matrix.of fun z _ => if z = 0 then 1 else 0

def PiY : Mat5 := Matrix.of fun z y => (if z = 0 then 1 - y else 0) + (if z = 1 then y else 0)

def SX0 : Mat5 := ofTab ![![0, 4, 3, 4, 0], ![0, 4, 2, 2, 4], ![0, 0, 3, 2, 3],
  ![0, 1, 0, 4, 4], ![0, 0, 0, 0, 0]]

def SX1 : Mat5 := ofTab ![![0, 0, 0, 0, 1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]

def SX2 : Mat5 := SX0

def SY0 : Mat5 := ofTab ![![0, 0, 3, 4, 4], ![0, 0, 0, 4, 4], ![0, 0, 3, 0, 3],
  ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]

def SY1 : Mat5 := ofTab ![![0, 0, 0, 3, 3], ![0, 0, 0, 1, 3], ![0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]

def SY2 : Mat5 := SY0

/-- c is homogeneous of degree a for the scaling action of the units. -/
def Homog (a : ℕ) (c : F5 → F5) : Prop := ∀ t z : F5, t ≠ 0 → t ^ a * c (t * z) = c z

theorem I5_eq : I5 = 1 := by
  decide

theorem idX0 : A1 * SX0 + PiX = 1 := by
  decide

theorem idX1 : A4 * SX1 + SX0 * A1 = 1 := by
  decide

theorem idX2 : A1 * SX2 + SX1 * A4 = 1 := by
  decide

theorem idY0 : B2 * SY0 + PiY = 1 := by
  decide

theorem idY1 : B3 * SY1 + SY0 * B2 = 1 := by
  decide

theorem idY2 : B2 * SY2 + SY1 * B3 = 1 := by
  decide

theorem idA14 : A1 * A4 = 0 := by
  decide

theorem idA41 : A4 * A1 = 0 := by
  decide

theorem idB23 : B2 * B3 = 0 := by
  decide

theorem idB32 : B3 * B2 = 0 := by
  decide

theorem idN23 : N2 * N3 = 0 := by
  decide

theorem idBN2 : B2 + N2 = 0 := by
  decide

theorem idBN3 : B3 + N3 = 0 := by
  decide

theorem idPiA1 : PiX * A1 = 0 := by
  decide

theorem colsum_A1 : Matrix.vecMul (fun _ => (1 : F5)) A1 = 0 := by
  decide

theorem colsum_B2 : Matrix.vecMul (fun _ => (1 : F5)) B2 = 0 := by
  decide

theorem mom1_B2 : Matrix.vecMul (fun z => z) B2 = 0 := by
  decide

theorem homOne : Homog 0 vOne := by
  unfold Homog
  decide

theorem homX1 : Homog 1 vX1 := by
  unfold Homog
  decide

theorem homX2 : Homog 2 vX2 := by
  unfold Homog
  decide

theorem homX4 : Homog 4 vX4 := by
  unfold Homog
  decide

theorem homX3 : Homog 3 vX3 := by
  unfold Homog
  decide

theorem homN2 : Homog 2 vN2 := by
  unfold Homog
  decide

theorem homN3 : Homog 3 vN3 := by
  unfold Homog
  decide

/-- Product of two Kronecker products of 5 x 5 matrices. -/
theorem pc_kk (A B C D : Mat5) : (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

/-! ## 9. Block matrices of Kronecker products acting on Fin m -> Pt -> F5 -/

/-- Entry formula for mulVec. -/
theorem pc_mulVec_apply {m n : Type} [Fintype n] (M : Matrix m n F5) (v : n → F5) (i : m) :
    Matrix.mulVec M v i = ∑ j, M i j * v j := rfl

/-- Entry formula for vecMul. -/
theorem pc_vecMul_apply {m n : Type} [Fintype m] (v : m → F5) (M : Matrix m n F5) (j : n) :
    Matrix.vecMul v M j = ∑ i, v i * M i j := rfl

theorem pc_sum_mulVec {ι : Type} [DecidableEq ι] (s : Finset ι) (A : ι → Mat25) (v : Pt → F5) :
    Matrix.mulVec (∑ k ∈ s, A k) v = ∑ k ∈ s, Matrix.mulVec (A k) v := by
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty, Matrix.zero_mulVec]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

theorem pc_mulVec_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (M : Mat25) (v : ι → Pt → F5) :
    Matrix.mulVec M (∑ k ∈ s, v k) = ∑ k ∈ s, Matrix.mulVec M (v k) := by
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty, Matrix.mulVec_zero]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]

theorem pc_tw_sum {ι : Type} (s : Finset ι) (w : ℕ) (g : Aff) (f : ι → Pt → F5) :
    tw w g (∑ k ∈ s, f k) = ∑ k ∈ s, tw w g (f k) := by
  funext x
  simp only [tw, Finset.sum_apply, Finset.mul_sum]

def blk {a b : ℕ} (D : Matrix (Fin a) (Fin b) Mat25) :
    (Fin b → Pt → F5) →ₗ[F5] (Fin a → Pt → F5) where
  toFun F i := ∑ j, Matrix.mulVec (D i j) (F j)
  map_add' := by
    intro F G
    funext i
    simp only [Pi.add_apply, Matrix.mulVec_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c F
    funext i
    simp only [Pi.smul_apply, Matrix.mulVec_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem blk_apply {a b : ℕ} (D : Matrix (Fin a) (Fin b) Mat25) (F : Fin b → Pt → F5)
    (i : Fin a) : blk D F i = ∑ j, Matrix.mulVec (D i j) (F j) := by
  rfl

theorem blk_mul {a b c : ℕ} (D : Matrix (Fin a) (Fin b) Mat25)
    (E : Matrix (Fin b) (Fin c) Mat25) (F : Fin c → Pt → F5) :
    blk (D * E) F = blk D (blk E F) := by
  funext i
  simp only [blk_apply, Matrix.mul_apply, pc_sum_mulVec, pc_mulVec_sum, Matrix.mulVec_mulVec]
  exact Finset.sum_comm

theorem blk_add {a b : ℕ} (D E : Matrix (Fin a) (Fin b) Mat25) (F : Fin b → Pt → F5) :
    blk (D + E) F = blk D F + blk E F := by
  funext i
  simp only [blk_apply, Pi.add_apply, Matrix.add_apply, Matrix.add_mulVec,
    Finset.sum_add_distrib]

theorem blk_one {a : ℕ} (F : Fin a → Pt → F5) :
    blk (1 : Matrix (Fin a) (Fin a) Mat25) F = F := by
  funext i
  rw [blk_apply, Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, Matrix.one_mulVec]
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj), Matrix.zero_mulVec]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem blk_zero {a b : ℕ} (F : Fin b → Pt → F5) :
    blk (0 : Matrix (Fin a) (Fin b) Mat25) F = 0 := by
  funext i
  simp only [blk_apply, Matrix.zero_apply, Matrix.zero_mulVec, Finset.sum_const_zero,
    Pi.zero_apply]

/-- Equivariance of a Kronecker product of circulants with homogeneous kernels. -/
theorem kr_circ_tw (α β : F5 → F5) (a₁ a₂ w w' : ℕ) (hα : Homog a₁ α) (hβ : Homog a₂ β)
    (hw : ∀ t : F5ˣ, (t : F5) ^ w = (t : F5) ^ (w' + a₁ + a₂)) (g : Aff) (F : Pt → F5) :
    Matrix.mulVec (Matrix.circulant α ⊗ₖ Matrix.circulant β) (tw w g F) =
      tw w' g (Matrix.mulVec (Matrix.circulant α ⊗ₖ Matrix.circulant β) F) := by
  funext x
  simp only [tw, pc_mulVec_apply, Matrix.kroneckerMap_apply, Matrix.circulant_apply,
    Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun y => ?_)
  have hy : (MulAction.toPerm g⁻¹ : Equiv.Perm Pt) y = g⁻¹ • y := rfl
  rw [hy]
  have ht0 : ((g.u⁻¹ : F5ˣ) : F5) ≠ 0 := Units.ne_zero _
  have e1 : (g⁻¹ • x).1 - (g⁻¹ • y).1 = ((g.u⁻¹ : F5ˣ) : F5) * (x.1 - y.1) := by
    simp only [smul_pt, inv_u, inv_v1]
    ring
  have e2 : (g⁻¹ • x).2 - (g⁻¹ • y).2 = ((g.u⁻¹ : F5ˣ) : F5) * (x.2 - y.2) := by
    simp only [smul_pt, inv_u, inv_v2]
    ring
  have h1 : (g.u : F5) ^ a₁ * ((g.u⁻¹ : F5ˣ) : F5) ^ a₁ = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have h2 : (g.u : F5) ^ a₂ * ((g.u⁻¹ : F5ˣ) : F5) ^ a₂ = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [e1, e2, ← hα ((g.u⁻¹ : F5ˣ) : F5) (x.1 - y.1) ht0,
    ← hβ ((g.u⁻¹ : F5ˣ) : F5) (x.2 - y.2) ht0, hw g.u]
  linear_combination
    (α (((g.u⁻¹ : F5ˣ) : F5) * (x.1 - y.1)) * β (((g.u⁻¹ : F5ˣ) : F5) * (x.2 - y.2)) *
      F (g⁻¹ • y) * (g.u : F5) ^ w') * ((g.u : F5) ^ a₂ * ((g.u⁻¹ : F5ˣ) : F5) ^ a₂) * h1 +
    (α (((g.u⁻¹ : F5ˣ) : F5) * (x.1 - y.1)) * β (((g.u⁻¹ : F5ˣ) : F5) * (x.2 - y.2)) *
      F (g⁻¹ • y) * (g.u : F5) ^ w') * h2

theorem zero_tw (w w' : ℕ) (g : Aff) (F : Pt → F5) :
    Matrix.mulVec (0 : Mat25) (tw w g F) = tw w' g (Matrix.mulVec (0 : Mat25) F) := by
  funext x
  simp only [Matrix.zero_mulVec, tw, Pi.zero_apply, mul_zero]

def BlockEquiv {a b : ℕ} (wt : Fin a → ℕ) (ws : Fin b → ℕ)
    (D : Matrix (Fin a) (Fin b) Mat25) : Prop :=
  ∀ (i : Fin a) (j : Fin b) (g : Aff) (F : Pt → F5),
    Matrix.mulVec (D i j) (tw (ws j) g F) = tw (wt i) g (Matrix.mulVec (D i j) F)

theorem blk_comm {a b : ℕ} {wt : Fin a → ℕ} {ws : Fin b → ℕ}
    {D : Matrix (Fin a) (Fin b) Mat25} (h : BlockEquiv wt ws D) (g : Aff)
    (F : Fin b → Pt → F5) : blk D (rhoP ws g F) = rhoP wt g (blk D F) := by
  have h' : ∀ (i : Fin a) (j : Fin b) (g : Aff) (F : Pt → F5),
      Matrix.mulVec (D i j) (tw (ws j) g F) = tw (wt i) g (Matrix.mulVec (D i j) F) := h
  funext i
  simp only [blk_apply, rhoP_apply, h', pc_tw_sum]

def blkHom {a b : ℕ} (wt : Fin a → ℕ) (ws : Fin b → ℕ) (D : Matrix (Fin a) (Fin b) Mat25)
    (h : BlockEquiv wt ws D) : PMod ws ⟶ PMod wt :=
  repHom (rhoP ws) (rhoP wt) (blk D) (blk_comm h)

theorem vecMul_kron (p q : F5 → F5) (A B : Mat5) :
    Matrix.vecMul (fun y : Pt => p y.1 * q y.2) (A ⊗ₖ B) =
      fun x => Matrix.vecMul p A x.1 * Matrix.vecMul q B x.2 := by
  funext x
  simp only [pc_vecMul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

/-- Sum of a weighted Kronecker-product image. -/
theorem pc_sum_kron (p q : F5 → F5) (A B : Mat5) (f : Pt → F5) :
    ∑ x : Pt, p x.1 * q x.2 * Matrix.mulVec (A ⊗ₖ B) f x =
      ∑ y : Pt, Matrix.vecMul p A y.1 * Matrix.vecMul q B y.2 * f y := by
  have h := Matrix.dotProduct_mulVec (fun x : Pt => p x.1 * q x.2) (A ⊗ₖ B) f
  rw [vecMul_kron p q A B] at h
  exact h

/-! ## 10. The resolution P3 -> P2 -> P1 -> P0 -> M and its contracting homotopy -/

def D1 : Matrix (Fin 1) (Fin 2) Mat25 := Matrix.of ![![I5 ⊗ₖ B2, A1 ⊗ₖ I5]]

def D2 : Matrix (Fin 2) (Fin 3) Mat25 :=
  Matrix.of ![![I5 ⊗ₖ B3, A1 ⊗ₖ I5, 0], ![0, I5 ⊗ₖ N2, A4 ⊗ₖ I5]]

def D3 : Matrix (Fin 3) (Fin 4) Mat25 :=
  Matrix.of ![![I5 ⊗ₖ B2, A1 ⊗ₖ I5, 0, 0], ![0, I5 ⊗ₖ N3, A4 ⊗ₖ I5, 0],
    ![0, 0, I5 ⊗ₖ B2, A1 ⊗ₖ I5]]

def H0 : Matrix (Fin 2) (Fin 1) Mat25 := Matrix.of ![![PiX ⊗ₖ SY0], ![SX0 ⊗ₖ I5]]

def H1 : Matrix (Fin 3) (Fin 2) Mat25 :=
  Matrix.of ![![PiX ⊗ₖ SY1, 0], ![SX0 ⊗ₖ I5, 0], ![0, SX1 ⊗ₖ I5]]

def H2 : Matrix (Fin 4) (Fin 3) Mat25 :=
  Matrix.of ![![PiX ⊗ₖ SY2, 0, 0], ![SX0 ⊗ₖ I5, 0, 0], ![0, SX1 ⊗ₖ I5, 0],
    ![0, 0, SX2 ⊗ₖ I5]]

def PP : Matrix (Fin 1) (Fin 1) Mat25 := Matrix.of ![![PiX ⊗ₖ PiY]]

theorem D1_equiv : BlockEquiv w0 w1 D1 := by
  intro i j g F
  fin_cases i
  fin_cases j
  · exact kr_circ_tw vOne vX2 0 2 2 0 homOne homX2 (fun t => upow_eq t (by norm_num)) g F
  · exact kr_circ_tw vX1 vOne 1 0 1 0 homX1 homOne (fun t => upow_eq t (by norm_num)) g F

theorem D2_equiv : BlockEquiv w1 w2 D2 := by
  intro i j g F
  fin_cases i <;> fin_cases j
  · exact kr_circ_tw vOne vX3 0 3 1 2 homOne homX3 (fun t => upow_eq t (by norm_num)) g F
  · exact kr_circ_tw vX1 vOne 1 0 3 2 homX1 homOne (fun t => upow_eq t (by norm_num)) g F
  · exact zero_tw _ _ g F
  · exact zero_tw _ _ g F
  · exact kr_circ_tw vOne vN2 0 2 3 1 homOne homN2 (fun t => upow_eq t (by norm_num)) g F
  · exact kr_circ_tw vX4 vOne 4 0 1 1 homX4 homOne (fun t => upow_eq t (by norm_num)) g F

theorem D3_equiv : BlockEquiv w2 w3 D3 := by
  intro i j g F
  fin_cases i <;> fin_cases j
  · exact kr_circ_tw vOne vX2 0 2 3 1 homOne homX2 (fun t => upow_eq t (by norm_num)) g F
  · exact kr_circ_tw vX1 vOne 1 0 2 1 homX1 homOne (fun t => upow_eq t (by norm_num)) g F
  · exact zero_tw _ _ g F
  · exact zero_tw _ _ g F
  · exact zero_tw _ _ g F
  · exact kr_circ_tw vOne vN3 0 3 2 3 homOne homN3 (fun t => upow_eq t (by norm_num)) g F
  · exact kr_circ_tw vX4 vOne 4 0 3 3 homX4 homOne (fun t => upow_eq t (by norm_num)) g F
  · exact zero_tw _ _ g F
  · exact zero_tw _ _ g F
  · exact zero_tw _ _ g F
  · exact kr_circ_tw vOne vX2 0 2 3 1 homOne homX2 (fun t => upow_eq t (by norm_num)) g F
  · exact kr_circ_tw vX1 vOne 1 0 2 1 homX1 homOne (fun t => upow_eq t (by norm_num)) g F

def d1 : PMod w1 ⟶ PMod w0 := blkHom w0 w1 D1 D1_equiv

def d2 : PMod w2 ⟶ PMod w1 := blkHom w1 w2 D2 D2_equiv

def d3 : PMod w3 ⟶ PMod w2 := blkHom w2 w3 D3 D3_equiv

/-- The cover P0 -> M: dP 0 maps to e0, a weight-0 generator of M. -/
def d0lin : (Fin 1 → Pt → F5) →ₗ[F5] (Fin 2 → F5) where
  toFun F := ![∑ y : Pt, F 0 y, ∑ y : Pt, y.2 * F 0 y]
  map_add' := by
    intro F G
    funext k
    fin_cases k <;> simp [Finset.sum_add_distrib, mul_add]
  map_smul' := by
    intro c F
    funext k
    fin_cases k <;> simp [Finset.mul_sum, mul_left_comm]

theorem pc_d0lin_apply (F : Fin 1 → Pt → F5) :
    d0lin F = ![∑ y : Pt, F 0 y, ∑ y : Pt, y.2 * F 0 y] := rfl

theorem d0lin_comm (g : Aff) (F : Fin 1 → Pt → F5) :
    d0lin (rhoP w0 g F) = rhoM g (d0lin F) := by
  have key : ∀ f : Pt → F5, ∑ y : Pt, f (g⁻¹ • y) = ∑ z : Pt, f z := by
    intro f
    refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun y => ?_)
    rfl
  have key2 : ∀ f : Pt → F5, ∑ y : Pt, y.2 * f (g⁻¹ • y) =
      g.v2 * ∑ z : Pt, f z + (g.u : F5) * ∑ z : Pt, z.2 * f z := by
    intro f
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun y => ?_)
    have hy : (MulAction.toPerm g⁻¹ : Equiv.Perm Pt) y = g⁻¹ • y := rfl
    rw [hy]
    have h2 : (g⁻¹ • y).2 = ((g.u⁻¹ : F5ˣ) : F5) * y.2 + -(((g.u⁻¹ : F5ˣ) : F5) * g.v2) := by
      simp only [smul_pt, inv_u, inv_v2]
    rw [h2]
    have hu : (g.u : F5) * ((g.u⁻¹ : F5ˣ) : F5) = 1 := Units.mul_inv g.u
    linear_combination (-(y.2 - g.v2) * f (g⁻¹ • y)) * hu
  have hw0 : ∀ y : Pt, rhoP w0 g F 0 y = F 0 (g⁻¹ • y) := by
    intro y
    rw [rhoP_apply]
    show (g.u : F5) ^ (0 : ℕ) * F 0 (g⁻¹ • y) = F 0 (g⁻¹ • y)
    rw [pow_zero, one_mul]
  rw [pc_d0lin_apply, pc_d0lin_apply, rhoM_apply]
  simp only [hw0, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [key (F 0), key2 (F 0)]

def d0 : PMod w0 ⟶ Mmod := repHom (rhoP w0) rhoM d0lin d0lin_comm

/-- F5-linear section of d0lin (part of the contracting homotopy). -/
def hm1 : (Fin 2 → F5) →ₗ[F5] (Fin 1 → Pt → F5) where
  toFun m _ y := (if y = ((0 : F5), (0 : F5)) then m 0 - m 1 else 0) +
    (if y = ((0 : F5), (1 : F5)) then m 1 else 0)
  map_add' := by
    intro m n
    funext k y
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' := by
    intro c m
    funext k y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem pc_hm1_apply (m : Fin 2 → F5) (k : Fin 1) (y : Pt) :
    hm1 m k y = (if y = ((0 : F5), (0 : F5)) then m 0 - m 1 else 0) +
      (if y = ((0 : F5), (1 : F5)) then m 1 else 0) := rfl

/-! Block entries of the identities below, each a statement about 5 x 5 Kronecker factors. -/

theorem pc_eD12_0 : (I5 ⊗ₖ B2) * (I5 ⊗ₖ B3) + (A1 ⊗ₖ I5) * (0 : Mat25) = 0 := by
  simp only [I5_eq, pc_kk, mul_one, mul_zero, add_zero, Matrix.kronecker_zero, idB23]

theorem pc_eD12_1 : (I5 ⊗ₖ B2) * (A1 ⊗ₖ I5) + (A1 ⊗ₖ I5) * (I5 ⊗ₖ N2) = 0 := by
  simp only [I5_eq, pc_kk, mul_one, one_mul]
  rw [← Matrix.kronecker_add, idBN2, Matrix.kronecker_zero]

theorem pc_eD12_2 : (I5 ⊗ₖ B2) * (0 : Mat25) + (A1 ⊗ₖ I5) * (A4 ⊗ₖ I5) = 0 := by
  simp only [I5_eq, pc_kk, mul_one, mul_zero, add_zero, Matrix.zero_kronecker, idA14]

theorem pc_eD23_00 :
    (I5 ⊗ₖ B3) * (I5 ⊗ₖ B2) + (A1 ⊗ₖ I5) * (0 : Mat25) + (0 : Mat25) * 0 = 0 := by
  simp only [I5_eq, pc_kk, mul_one, mul_zero, add_zero, Matrix.kronecker_zero, idB32]

theorem pc_eD23_01 :
    (I5 ⊗ₖ B3) * (A1 ⊗ₖ I5) + (A1 ⊗ₖ I5) * (I5 ⊗ₖ N3) + (0 : Mat25) * 0 = 0 := by
  simp only [I5_eq, pc_kk, mul_one, one_mul, mul_zero, add_zero]
  rw [← Matrix.kronecker_add, idBN3, Matrix.kronecker_zero]

theorem pc_eD23_02 :
    (I5 ⊗ₖ B3) * (0 : Mat25) + (A1 ⊗ₖ I5) * (A4 ⊗ₖ I5) + (0 : Mat25) * (I5 ⊗ₖ B2) = 0 := by
  simp only [I5_eq, pc_kk, mul_one, mul_zero, zero_mul, add_zero, Matrix.zero_kronecker,
    idA14]

theorem pc_eD23_03 :
    (I5 ⊗ₖ B3) * (0 : Mat25) + (A1 ⊗ₖ I5) * 0 + (0 : Mat25) * (A1 ⊗ₖ I5) = 0 := by
  simp only [mul_zero, zero_mul, add_zero]

theorem pc_eD23_10 :
    (0 : Mat25) * (I5 ⊗ₖ B2) + (I5 ⊗ₖ N2) * 0 + (A4 ⊗ₖ I5) * 0 = 0 := by
  simp only [mul_zero, zero_mul, add_zero]

theorem pc_eD23_11 :
    (0 : Mat25) * (A1 ⊗ₖ I5) + (I5 ⊗ₖ N2) * (I5 ⊗ₖ N3) + (A4 ⊗ₖ I5) * 0 = 0 := by
  simp only [I5_eq, pc_kk, mul_one, mul_zero, zero_mul, add_zero, Matrix.kronecker_zero,
    idN23]

theorem pc_eD23_12 :
    (0 : Mat25) * 0 + (I5 ⊗ₖ N2) * (A4 ⊗ₖ I5) + (A4 ⊗ₖ I5) * (I5 ⊗ₖ B2) = 0 := by
  simp only [I5_eq, pc_kk, mul_one, one_mul, mul_zero, zero_add]
  rw [← Matrix.kronecker_add, add_comm, idBN2, Matrix.kronecker_zero]

theorem pc_eD23_13 :
    (0 : Mat25) * 0 + (I5 ⊗ₖ N2) * 0 + (A4 ⊗ₖ I5) * (A1 ⊗ₖ I5) = 0 := by
  simp only [I5_eq, pc_kk, mul_one, mul_zero, add_zero, Matrix.zero_kronecker, idA41]

theorem pc_eH0 :
    (I5 ⊗ₖ B2) * (PiX ⊗ₖ SY0) + (A1 ⊗ₖ I5) * (SX0 ⊗ₖ I5) + PiX ⊗ₖ PiY = 1 := by
  simp only [I5_eq, pc_kk, mul_one, one_mul]
  have k : PiX ⊗ₖ (B2 * SY0) + PiX ⊗ₖ PiY + (A1 * SX0) ⊗ₖ (1 : Mat5) = 1 := by
    rw [← Matrix.kronecker_add, idY0, ← Matrix.add_kronecker, add_comm PiX, idX0,
      Matrix.one_kronecker_one]
  rw [← k]
  abel

theorem pc_eH1_00 :
    (PiX ⊗ₖ SY0) * (I5 ⊗ₖ B2) + ((I5 ⊗ₖ B3) * (PiX ⊗ₖ SY1) + (A1 ⊗ₖ I5) * (SX0 ⊗ₖ I5) +
      (0 : Mat25) * 0) = 1 := by
  simp only [I5_eq, pc_kk, mul_one, one_mul, mul_zero, add_zero]
  have k : PiX ⊗ₖ (SY0 * B2) + PiX ⊗ₖ (B3 * SY1) + (A1 * SX0) ⊗ₖ (1 : Mat5) = 1 := by
    rw [← Matrix.kronecker_add, add_comm (SY0 * B2), idY1, ← Matrix.add_kronecker,
      add_comm PiX, idX0, Matrix.one_kronecker_one]
  rw [← k]
  abel

theorem pc_eH1_01 :
    (PiX ⊗ₖ SY0) * (A1 ⊗ₖ I5) + ((I5 ⊗ₖ B3) * (0 : Mat25) + (A1 ⊗ₖ I5) * 0 +
      (0 : Mat25) * (SX1 ⊗ₖ I5)) = 0 := by
  simp only [I5_eq, pc_kk, mul_one, mul_zero, zero_mul, add_zero, Matrix.zero_kronecker,
    idPiA1]

theorem pc_eH1_10 :
    (SX0 ⊗ₖ I5) * (I5 ⊗ₖ B2) + ((0 : Mat25) * (PiX ⊗ₖ SY1) + (I5 ⊗ₖ N2) * (SX0 ⊗ₖ I5) +
      (A4 ⊗ₖ I5) * 0) = 0 := by
  simp only [I5_eq, pc_kk, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  rw [← Matrix.kronecker_add, idBN2, Matrix.kronecker_zero]

theorem pc_eH1_11 :
    (SX0 ⊗ₖ I5) * (A1 ⊗ₖ I5) + ((0 : Mat25) * 0 + (I5 ⊗ₖ N2) * 0 +
      (A4 ⊗ₖ I5) * (SX1 ⊗ₖ I5)) = 1 := by
  simp only [I5_eq, pc_kk, mul_one, mul_zero, add_zero, zero_add]
  rw [← Matrix.add_kronecker, add_comm (SX0 * A1), idX1, Matrix.one_kronecker_one]

theorem pc_eH2_00 :
    (PiX ⊗ₖ SY1) * (I5 ⊗ₖ B3) + (0 : Mat25) * 0 + ((I5 ⊗ₖ B2) * (PiX ⊗ₖ SY2) +
      (A1 ⊗ₖ I5) * (SX0 ⊗ₖ I5) + (0 : Mat25) * 0 + (0 : Mat25) * 0) = 1 := by
  simp only [I5_eq, pc_kk, mul_one, one_mul, mul_zero, add_zero]
  have k : PiX ⊗ₖ (SY1 * B3) + PiX ⊗ₖ (B2 * SY2) + (A1 * SX0) ⊗ₖ (1 : Mat5) = 1 := by
    rw [← Matrix.kronecker_add, add_comm (SY1 * B3), idY2, ← Matrix.add_kronecker,
      add_comm PiX, idX0, Matrix.one_kronecker_one]
  rw [← k]
  abel

theorem pc_eH2_01 :
    (PiX ⊗ₖ SY1) * (A1 ⊗ₖ I5) + (0 : Mat25) * (I5 ⊗ₖ N2) + ((I5 ⊗ₖ B2) * (0 : Mat25) +
      (A1 ⊗ₖ I5) * 0 + (0 : Mat25) * (SX1 ⊗ₖ I5) + (0 : Mat25) * 0) = 0 := by
  simp only [I5_eq, pc_kk, mul_one, mul_zero, zero_mul, add_zero, Matrix.zero_kronecker,
    idPiA1]

theorem pc_eH2_02 :
    (PiX ⊗ₖ SY1) * (0 : Mat25) + (0 : Mat25) * (A4 ⊗ₖ I5) + ((I5 ⊗ₖ B2) * (0 : Mat25) +
      (A1 ⊗ₖ I5) * 0 + (0 : Mat25) * 0 + (0 : Mat25) * (SX2 ⊗ₖ I5)) = 0 := by
  simp only [mul_zero, zero_mul, add_zero]

theorem pc_eH2_10 :
    (SX0 ⊗ₖ I5) * (I5 ⊗ₖ B3) + (0 : Mat25) * 0 + ((0 : Mat25) * (PiX ⊗ₖ SY2) +
      (I5 ⊗ₖ N3) * (SX0 ⊗ₖ I5) + (A4 ⊗ₖ I5) * 0 + (0 : Mat25) * 0) = 0 := by
  simp only [I5_eq, pc_kk, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  rw [← Matrix.kronecker_add, idBN3, Matrix.kronecker_zero]

theorem pc_eH2_11 :
    (SX0 ⊗ₖ I5) * (A1 ⊗ₖ I5) + (0 : Mat25) * (I5 ⊗ₖ N2) + ((0 : Mat25) * 0 +
      (I5 ⊗ₖ N3) * 0 + (A4 ⊗ₖ I5) * (SX1 ⊗ₖ I5) + (0 : Mat25) * 0) = 1 := by
  simp only [I5_eq, pc_kk, mul_one, mul_zero, zero_mul, add_zero, zero_add]
  rw [← Matrix.add_kronecker, add_comm (SX0 * A1), idX1, Matrix.one_kronecker_one]

theorem pc_eH2_12 :
    (SX0 ⊗ₖ I5) * (0 : Mat25) + (0 : Mat25) * (A4 ⊗ₖ I5) + ((0 : Mat25) * 0 +
      (I5 ⊗ₖ N3) * 0 + (A4 ⊗ₖ I5) * 0 + (0 : Mat25) * (SX2 ⊗ₖ I5)) = 0 := by
  simp only [mul_zero, zero_mul, add_zero]

theorem pc_eH2_20 :
    (0 : Mat25) * (I5 ⊗ₖ B3) + (SX1 ⊗ₖ I5) * 0 + ((0 : Mat25) * (PiX ⊗ₖ SY2) +
      (0 : Mat25) * (SX0 ⊗ₖ I5) + (I5 ⊗ₖ B2) * 0 + (A1 ⊗ₖ I5) * 0) = 0 := by
  simp only [mul_zero, zero_mul, add_zero]

theorem pc_eH2_21 :
    (0 : Mat25) * (A1 ⊗ₖ I5) + (SX1 ⊗ₖ I5) * (I5 ⊗ₖ N2) + ((0 : Mat25) * 0 +
      (0 : Mat25) * 0 + (I5 ⊗ₖ B2) * (SX1 ⊗ₖ I5) + (A1 ⊗ₖ I5) * 0) = 0 := by
  simp only [I5_eq, pc_kk, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  rw [← Matrix.kronecker_add, add_comm, idBN2, Matrix.kronecker_zero]

theorem pc_eH2_22 :
    (0 : Mat25) * 0 + (SX1 ⊗ₖ I5) * (A4 ⊗ₖ I5) + ((0 : Mat25) * 0 +
      (0 : Mat25) * 0 + (I5 ⊗ₖ B2) * 0 + (A1 ⊗ₖ I5) * (SX2 ⊗ₖ I5)) = 1 := by
  simp only [I5_eq, pc_kk, mul_one, mul_zero, add_zero, zero_add]
  rw [← Matrix.add_kronecker, add_comm (SX1 * A4), idX2, Matrix.one_kronecker_one]

theorem DD12 : D1 * D2 = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
  fin_cases i
  fin_cases j
  · exact pc_eD12_0
  · exact pc_eD12_1
  · exact pc_eD12_2

theorem DD23 : D2 * D3 = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.zero_apply]
  fin_cases i <;> fin_cases j
  · exact pc_eD23_00
  · exact pc_eD23_01
  · exact pc_eD23_02
  · exact pc_eD23_03
  · exact pc_eD23_10
  · exact pc_eD23_11
  · exact pc_eD23_12
  · exact pc_eD23_13

theorem hom0 : D1 * H0 + PP = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i
  fin_cases j
  exact pc_eH0

theorem hom1 : H0 * D1 + D2 * H1 = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · exact pc_eH1_00
  · exact pc_eH1_01
  · exact pc_eH1_10
  · exact pc_eH1_11

theorem hom2 : H1 * D2 + D3 * H2 = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_four]
  fin_cases i <;> fin_cases j
  · exact pc_eH2_00
  · exact pc_eH2_01
  · exact pc_eH2_02
  · exact pc_eH2_10
  · exact pc_eH2_11
  · exact pc_eH2_12
  · exact pc_eH2_20
  · exact pc_eH2_21
  · exact pc_eH2_22

theorem d0_hm1 (m : Fin 2 → F5) : d0lin (hm1 m) = m := by
  rw [pc_d0lin_apply]
  funext k
  fin_cases k
  · simp [pc_hm1_apply, Finset.sum_add_distrib, Finset.sum_ite_eq']
  · simp [pc_hm1_apply, Finset.sum_add_distrib, mul_add, mul_ite, Finset.sum_ite_eq']

theorem PP_eq (F : Fin 1 → Pt → F5) : blk PP F = hm1 (d0lin F) := by
  funext i x
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [blk_apply, Fin.sum_univ_one, pc_hm1_apply, pc_d0lin_apply]
  show ∑ y : Pt, (PiX x.1 y.1 * PiY x.2 y.2) * F 0 y = _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨x1, x2⟩ := x
  simp only [PiX, PiY, Matrix.of_apply]
  by_cases h1 : x1 = 0
  · subst h1
    by_cases h2 : x2 = 0
    · subst h2
      simp [sub_mul, Finset.sum_sub_distrib]
    · by_cases h3 : x2 = 1
      · subst h3
        simp
      · simp [h2, h3]
  · simp [h1]

theorem d0_D1 (F : Fin 2 → Pt → F5) : d0lin (blk D1 F) = 0 := by
  have hb : ∀ y : Pt, blk D1 F 0 y =
      Matrix.mulVec (I5 ⊗ₖ B2) (F 0) y + Matrix.mulVec (A1 ⊗ₖ I5) (F 1) y := by
    intro y
    rw [blk_apply, Fin.sum_univ_two]
    rfl
  have s1 : ∀ (A B : Mat5) (f : Pt → F5), ∑ y : Pt, Matrix.mulVec (A ⊗ₖ B) f y =
      ∑ y : Pt, Matrix.vecMul (fun _ => (1 : F5)) A y.1 *
        Matrix.vecMul (fun _ => (1 : F5)) B y.2 * f y := by
    intro A B f
    rw [← pc_sum_kron (fun _ => (1 : F5)) (fun _ => (1 : F5)) A B f]
    simp only [one_mul]
  have s2 : ∀ (A B : Mat5) (f : Pt → F5), ∑ y : Pt, y.2 * Matrix.mulVec (A ⊗ₖ B) f y =
      ∑ y : Pt, Matrix.vecMul (fun _ => (1 : F5)) A y.1 *
        Matrix.vecMul (fun z => z) B y.2 * f y := by
    intro A B f
    rw [← pc_sum_kron (fun _ => (1 : F5)) (fun z => z) A B f]
    simp only [one_mul]
  rw [pc_d0lin_apply]
  simp only [hb, Finset.sum_add_distrib, mul_add, s1, s2, colsum_A1, colsum_B2, mom1_B2,
    Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  funext k
  fin_cases k <;> rfl

theorem exact0 (F : Fin 1 → Pt → F5) (hF : d0lin F = 0) : F = blk D1 (blk H0 F) := by
  have h : blk (D1 * H0 + PP) F = blk 1 F := by rw [hom0]
  simp only [blk_add, blk_mul, blk_one, PP_eq, hF, map_zero, add_zero] at h
  exact h.symm

theorem exact1 (F : Fin 2 → Pt → F5) (hF : blk D1 F = 0) : F = blk D2 (blk H1 F) := by
  have h : blk (H0 * D1 + D2 * H1) F = blk 1 F := by rw [hom1]
  simp only [blk_add, blk_mul, blk_one, hF, map_zero, zero_add] at h
  exact h.symm

theorem exact2 (F : Fin 3 → Pt → F5) (hF : blk D2 F = 0) : F = blk D3 (blk H2 F) := by
  have h : blk (H1 * D2 + D3 * H2) F = blk 1 F := by rw [hom2]
  simp only [blk_add, blk_mul, blk_one, hF, map_zero, zero_add] at h
  exact h.symm

theorem d1_d0 : d1 ≫ d0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  show rhoM.asModuleEquiv.symm (d0lin ((rhoP w0).asModuleEquiv
    ((rhoP w0).asModuleEquiv.symm (blk D1 ((rhoP w1).asModuleEquiv x))))) = 0
  rw [LinearEquiv.apply_symm_apply, d0_D1, map_zero]

theorem d2_d1 : d2 ≫ d1 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  show (rhoP w0).asModuleEquiv.symm (blk D1 ((rhoP w1).asModuleEquiv
    ((rhoP w1).asModuleEquiv.symm (blk D2 ((rhoP w2).asModuleEquiv x))))) = 0
  rw [LinearEquiv.apply_symm_apply, ← blk_mul, DD12, blk_zero, map_zero]

theorem d3_d2 : d3 ≫ d2 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  show (rhoP w1).asModuleEquiv.symm (blk D2 ((rhoP w2).asModuleEquiv
    ((rhoP w2).asModuleEquiv.symm (blk D3 ((rhoP w3).asModuleEquiv x))))) = 0
  rw [LinearEquiv.apply_symm_apply, ← blk_mul, DD23, blk_zero, map_zero]

/-! ## 11. Syzygies and the three short exact sequences 0 -> Om(k+1) -> P_k -> Om(k) -> 0 -/

abbrev Om1 : ModuleCat.{0} KG := ModuleCat.of KG (LinearMap.ker d0.hom)

abbrev Om2 : ModuleCat.{0} KG := ModuleCat.of KG (LinearMap.ker d1.hom)

abbrev Om3 : ModuleCat.{0} KG := ModuleCat.of KG (LinearMap.ker d2.hom)

theorem d1_mem (x : PMod w1) : d1.hom x ∈ LinearMap.ker d0.hom := by
  have h := congrArg (fun φ : PMod w1 ⟶ Mmod => φ.hom x) d1_d0
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h
  exact LinearMap.mem_ker.2 h

theorem d2_mem (x : PMod w2) : d2.hom x ∈ LinearMap.ker d1.hom := by
  have h := congrArg (fun φ : PMod w2 ⟶ PMod w0 => φ.hom x) d2_d1
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h
  exact LinearMap.mem_ker.2 h

theorem d3_mem (x : PMod w3) : d3.hom x ∈ LinearMap.ker d2.hom := by
  have h := congrArg (fun φ : PMod w3 ⟶ PMod w1 => φ.hom x) d3_d2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h
  exact LinearMap.mem_ker.2 h

theorem pb_d0_apply (x : (rhoP w0).asModule) :
    rhoM.asModuleEquiv (d0.hom x) = d0lin ((rhoP w0).asModuleEquiv x) := by
  rw [d0, repHom_apply, LinearEquiv.apply_symm_apply]

theorem pb_d1_apply (x : (rhoP w1).asModule) :
    (rhoP w0).asModuleEquiv (d1.hom x) = blk D1 ((rhoP w1).asModuleEquiv x) := by
  rw [d1, blkHom, repHom_apply, LinearEquiv.apply_symm_apply]

theorem pb_d2_apply (x : (rhoP w2).asModule) :
    (rhoP w1).asModuleEquiv (d2.hom x) = blk D2 ((rhoP w2).asModuleEquiv x) := by
  rw [d2, blkHom, repHom_apply, LinearEquiv.apply_symm_apply]

theorem pb_d3_apply (x : (rhoP w3).asModule) :
    (rhoP w2).asModuleEquiv (d3.hom x) = blk D3 ((rhoP w3).asModuleEquiv x) := by
  rw [d3, blkHom, repHom_apply, LinearEquiv.apply_symm_apply]

def d1p : PMod w1 ⟶ Om1 :=
  ModuleCat.ofHom (LinearMap.codRestrict (LinearMap.ker d0.hom) d1.hom d1_mem)

def d2p : PMod w2 ⟶ Om2 :=
  ModuleCat.ofHom (LinearMap.codRestrict (LinearMap.ker d1.hom) d2.hom d2_mem)

def d3p : PMod w3 ⟶ Om3 :=
  ModuleCat.ofHom (LinearMap.codRestrict (LinearMap.ker d2.hom) d3.hom d3_mem)

theorem pb_d1p_val (y : PMod w1) : (d1p.hom y).1 = d1.hom y := by
  rw [d1p, ModuleCat.hom_ofHom, LinearMap.codRestrict_apply]

theorem pb_d2p_val (y : PMod w2) : (d2p.hom y).1 = d2.hom y := by
  rw [d2p, ModuleCat.hom_ofHom, LinearMap.codRestrict_apply]

def inc1 : Om1 ⟶ PMod w0 := ModuleCat.ofHom (LinearMap.ker d0.hom).subtype

def inc2 : Om2 ⟶ PMod w1 := ModuleCat.ofHom (LinearMap.ker d1.hom).subtype

def inc3 : Om3 ⟶ PMod w2 := ModuleCat.ofHom (LinearMap.ker d2.hom).subtype

theorem inc1_d0 : inc1 ≫ d0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact LinearMap.mem_ker.1 x.2

theorem inc2_d1p : inc2 ≫ d1p = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact Subtype.ext (LinearMap.mem_ker.1 x.2)

theorem inc3_d2p : inc3 ≫ d2p = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact Subtype.ext (LinearMap.mem_ker.1 x.2)

abbrev S0 : ShortComplex (ModuleCat.{0} KG) := ShortComplex.mk inc1 d0 inc1_d0

abbrev S1 : ShortComplex (ModuleCat.{0} KG) := ShortComplex.mk inc2 d1p inc2_d1p

abbrev S2 : ShortComplex (ModuleCat.{0} KG) := ShortComplex.mk inc3 d2p inc3_d2p

theorem S0_shortExact : S0.ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro y
    constructor
    · intro hy
      exact ⟨⟨y, LinearMap.mem_ker.2 hy⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact LinearMap.mem_ker.1 x.2
  · intro a b hab
    exact Subtype.ext hab
  · intro z
    refine ⟨(rhoP w0).asModuleEquiv.symm (hm1 (rhoM.asModuleEquiv z)), ?_⟩
    change d0.hom _ = z
    apply rhoM.asModuleEquiv.injective
    rw [pb_d0_apply, LinearEquiv.apply_symm_apply, d0_hm1]

theorem S1_shortExact : S1.ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro y
    constructor
    · intro hy
      change d1p.hom y = 0 at hy
      have h3 : (d1p.hom y).1 = (0 : Om1).1 := by rw [hy]
      rw [pb_d1p_val] at h3
      exact ⟨⟨y, LinearMap.mem_ker.2 h3⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      change d1p.hom (inc2.hom x) = 0
      apply Subtype.ext
      rw [pb_d1p_val]
      exact LinearMap.mem_ker.1 x.2
  · intro a b hab
    exact Subtype.ext hab
  · intro z
    have hz : d0lin ((rhoP w0).asModuleEquiv z.1) = 0 := by
      have h := congrArg rhoM.asModuleEquiv (LinearMap.mem_ker.1 z.2)
      rw [pb_d0_apply, map_zero] at h
      exact h
    refine ⟨(rhoP w1).asModuleEquiv.symm (blk H0 ((rhoP w0).asModuleEquiv z.1)), ?_⟩
    change d1p.hom _ = z
    apply Subtype.ext
    rw [pb_d1p_val]
    apply (rhoP w0).asModuleEquiv.injective
    rw [pb_d1_apply, LinearEquiv.apply_symm_apply]
    exact (exact0 _ hz).symm

theorem S2_shortExact : S2.ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro y
    constructor
    · intro hy
      change d2p.hom y = 0 at hy
      have h3 : (d2p.hom y).1 = (0 : Om2).1 := by rw [hy]
      rw [pb_d2p_val] at h3
      exact ⟨⟨y, LinearMap.mem_ker.2 h3⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      change d2p.hom (inc3.hom x) = 0
      apply Subtype.ext
      rw [pb_d2p_val]
      exact LinearMap.mem_ker.1 x.2
  · intro a b hab
    exact Subtype.ext hab
  · intro z
    have hz : blk D1 ((rhoP w1).asModuleEquiv z.1) = 0 := by
      have h := congrArg (rhoP w0).asModuleEquiv (LinearMap.mem_ker.1 z.2)
      rw [pb_d1_apply, map_zero] at h
      exact h
    refine ⟨(rhoP w2).asModuleEquiv.symm (blk H1 ((rhoP w1).asModuleEquiv z.1)), ?_⟩
    change d2p.hom _ = z
    apply Subtype.ext
    rw [pb_d2p_val]
    apply (rhoP w1).asModuleEquiv.injective
    rw [pb_d2_apply, LinearEquiv.apply_symm_apply]
    exact (exact1 _ hz).symm

theorem d3p_surj : Function.Surjective d3p.hom := by
  intro z
  have hz : blk D2 ((rhoP w2).asModuleEquiv z.1) = 0 := by
    have h := congrArg (rhoP w1).asModuleEquiv (LinearMap.mem_ker.1 z.2)
    rw [pb_d2_apply, map_zero] at h
    exact h
  refine ⟨(rhoP w3).asModuleEquiv.symm (blk H2 ((rhoP w2).asModuleEquiv z.1)), ?_⟩
  apply Subtype.ext
  change d3.hom _ = z.1
  apply (rhoP w2).asModuleEquiv.injective
  rw [pb_d3_apply, LinearEquiv.apply_symm_apply]
  exact (exact2 _ hz).symm

/-! ## 12. Hom(Om3, M) = 0: the top of P3 has weights 2 and 3, M has weights 0 and 1 -/

theorem Mwt_zero (w : ℕ) (hw : w % 4 = 2 ∨ w % 4 = 3) (m : Mmod) (hm : IsWt w m) : m = 0 := by
  have h : rhoM (hU two) (rhoM.asModuleEquiv m) =
      ((two : F5ˣ) : F5) ^ w • rhoM.asModuleEquiv m := by
    calc rhoM (hU two) (rhoM.asModuleEquiv m)
        = (1 : F5) • rhoM (hU two) (rhoM.asModuleEquiv m) := (one_smul _ _).symm
      _ = rhoM.asModuleEquiv (MonoidAlgebra.single (hU two) (1 : F5) • m) :=
          (pb_smul rhoM (hU two) 1 m).symm
      _ = rhoM.asModuleEquiv (MonoidAlgebra.single (1 : Aff) (((two : F5ˣ) : F5) ^ w) • m) :=
          congrArg rhoM.asModuleEquiv (hm two)
      _ = ((two : F5ˣ) : F5) ^ w • rhoM 1 (rhoM.asModuleEquiv m) := pb_smul rhoM 1 _ m
      _ = ((two : F5ˣ) : F5) ^ w • rhoM.asModuleEquiv m := by
          first
          | (rw [map_one]; done)
          | (rw [map_one]; rfl)
  have h0 : rhoM.asModuleEquiv m 0 = ((two : F5ˣ) : F5) ^ w * rhoM.asModuleEquiv m 0 :=
    congrFun h 0
  have h1 : (0 : F5) * rhoM.asModuleEquiv m 0 + 2 * rhoM.asModuleEquiv m 1 =
      ((two : F5ˣ) : F5) ^ w * rhoM.asModuleEquiv m 1 := congrFun h 1
  have hp : ((two : F5ˣ) : F5) ^ w = ((two : F5ˣ) : F5) ^ (w % 4) :=
    upow_eq two (Nat.mod_mod w 4).symm
  rw [hp] at h0 h1
  have hx0 : rhoM.asModuleEquiv m 0 = 0 := by
    rcases hw with hw | hw
    · rw [hw] at h0
      exact (show ∀ a : F5, a = ((two : F5ˣ) : F5) ^ 2 * a → a = 0 by decide) _ h0
    · rw [hw] at h0
      exact (show ∀ a : F5, a = ((two : F5ˣ) : F5) ^ 3 * a → a = 0 by decide) _ h0
  have hx1 : rhoM.asModuleEquiv m 1 = 0 := by
    rcases hw with hw | hw
    · rw [hw] at h1
      exact (show ∀ a b : F5, (0 : F5) * b + 2 * a = ((two : F5ˣ) : F5) ^ 2 * a → a = 0 by
        decide) _ _ h1
    · rw [hw] at h1
      exact (show ∀ a b : F5, (0 : F5) * b + 2 * a = ((two : F5ˣ) : F5) ^ 3 * a → a = 0 by
        decide) _ _ h1
  apply rhoM.asModuleEquiv.injective
  rw [map_zero]
  funext i
  fin_cases i
  · exact hx0
  · exact hx1

theorem homP3M (f : PMod w3 ⟶ Mmod) : f = 0 := by
  apply hom_ext_dP
  intro k
  rw [ModuleCat.hom_zero, LinearMap.zero_apply]
  have hw : w3 k % 4 = 2 ∨ w3 k % 4 = 3 := by
    fin_cases k <;> decide
  exact Mwt_zero (w3 k) hw _ (hom_isWt f (w3 k) (dP w3 k) (dP_isWt w3 k))

theorem homOm3M (f : Om3 ⟶ Mmod) : f = 0 := by
  have hepi : Epi d3p := (ModuleCat.epi_iff_surjective d3p).2 d3p_surj
  have h : d3p ≫ f = d3p ≫ 0 := by
    rw [homP3M (d3p ≫ f), Limits.comp_zero]
  exact (cancel_epi d3p).1 h

/-! ## 13. Dimension shifting -/

theorem ext_shift {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {S : ShortComplex C} (hS : S.ShortExact) (hP : Projective S.X₂) (Y : C) (n : ℕ)
    (h : Subsingleton (Abelian.Ext S.X₁ Y n)) :
    Subsingleton (Abelian.Ext S.X₃ Y (n + 1)) := by
  have key : ∀ x : Abelian.Ext S.X₃ Y (n + 1), x = 0 := by
    intro x
    have h0 : (Abelian.Ext.mk₀ S.g).comp x (zero_add (n + 1)) = 0 :=
      Abelian.Ext.eq_zero_of_projective _
    obtain ⟨x₁, hx₁⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS Y x h0 (add_comm 1 n)
    rw [← hx₁, Subsingleton.elim x₁ 0, Abelian.Ext.comp_zero]
  exact ⟨fun a b => (key a).trans (key b).symm⟩

theorem ext0_of_hom {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X Y : C}
    (h : ∀ f : X ⟶ Y, f = 0) : Subsingleton (Abelian.Ext X Y 0) := by
  have : Subsingleton (X ⟶ Y) := ⟨fun f g => (h f).trans (h g).symm⟩
  exact Equiv.subsingleton (Abelian.Ext.homEquiv₀ (X := X) (Y := Y))

/-- Om3 -> Ext^0, then dimension shifting along S2, S1, S0. -/
theorem ext3_subsingleton [HasExt.{1} (ModuleCat.{0} KG)] :
    Subsingleton (Abelian.Ext Mmod Mmod 3) := by
  have h0 : Subsingleton (Abelian.Ext Om3 Mmod 0) := ext0_of_hom homOm3M
  have h1 : Subsingleton (Abelian.Ext Om2 Mmod 1) :=
    ext_shift S2_shortExact (projective_PMod w2) Mmod 0 h0
  have h2 : Subsingleton (Abelian.Ext Om1 Mmod 2) :=
    ext_shift S1_shortExact (projective_PMod w1) Mmod 1 h1
  exact ext_shift S0_shortExact (projective_PMod w0) Mmod 2 h2

/-! ## 14. Assembly -/

theorem not_main : ¬ (type_of% @OMA.S_arxiv_2310_12748.main) := by
  intro h
  let : HasExt.{1} (ModuleCat.{0} KG) := HasExt.standard _
  have h3 : Nontrivial (Abelian.Ext Mmod Mmod 3) :=
    h Aff F5 Mmod Mmod_finite Mmod_indecomposable ext1_nontrivial 3 (by norm_num)
  exact (not_nontrivial_iff_subsingleton.mpr ext3_subsingleton) h3

end

end Disproof2310

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2310_12748.main) :=
  _root_.Disproof2310.not_main
