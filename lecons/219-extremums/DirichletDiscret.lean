import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Principe de Dirichlet discret et terme d'ordre zéro

Formalisation d'une partie de la fiche « Principe de Dirichlet discret et gradient conjugué »
(M. Hua, octobre 2026), `dirichlet-gradient-conjugue.tex`. Les numéros sont ceux de la fiche.

## Ce qui est vérifié

* Section 2, identité (eq:energie) : pour `R` symétrique et `R x* = F`, l'énergie
  `J(x) = ½ ⟨Rx, x⟩ - ⟨F, x⟩` vérifie `J(x) - J(x*) = ½ ‖x - x*‖²_R`
  (`J_sub_J`).
* Proposition 2.2 (principe de Dirichlet discret), point 3, sous la forme générale qui suit sa
  preuve : si `R` est définie positive, `J` a un unique minimiseur, caractérisé par l'équation
  d'Euler `R x* = F` (`minimiseur_iff`, `existe_unique_minimiseur`).
* Section 5 : l'effet du terme d'ordre zéro `T⁻¹ ‖φ‖²` ajouté à l'énergie. Si `φ_T` résout
  `(R + T⁻¹ I) φ_T = F`, alors `0 ≤ J(φ_T) - J(φ*) ≤ C² ⟨Rφ*, φ*⟩ / (2 T²)`, où `C` est une
  constante de Poincaré : `‖x‖² ≤ C ⟨Rx, x⟩`, par exemple `C = 1 / λ_min(R)`
  (`terme_ordre_zero`). Le terme d'ordre zéro ne coûte donc que `T⁻²` sur l'énergie : c'est
  l'étape 1 de la preuve du théorème 1 de A. Gloria, *Reduction of the resonance error. Part 1*,
  M3AS 21 (2011), estimation (3.7), doi:10.1142/S0218202511005507. On la démontre d'abord pour
  deux formes bilinéaires abstraites (`energie_sub_energie_le`), comme chez Gloria, puis pour
  les matrices.

## Écarts avec la fiche

* Aucun énoncé de la fiche ne s'est révélé faux.

## Omis

Le lemme de sommation par parties et la définie positivité de la matrice `R` de la grille
(proposition 2.2, points 1 et 2) ; les bornes de Wiener ; les méthodes de gradient et leur vitesse.
-/

open Matrix

namespace DirichletDiscret

/-! ### Deux formes bilinéaires : l'étape 1 de Gloria -/

section Abstrait

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem forme_sub_sub {a : LinearMap.BilinForm ℝ V} (ha : ∀ x y, a x y = a y x) (x y : V) :
    a (x - y) (x - y) = a x x - 2 * a y x + a y y := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [ha x y]
  ring

/-- `2 s b(x, y) ≤ s² b(x, x) + b(y, y)` pour une forme symétrique positive : on développe
`b(s x - y, s x - y) ≥ 0`. -/
theorem deux_mul_forme_le {b : LinearMap.BilinForm ℝ V} (hb : ∀ x y, b x y = b y x)
    (hb0 : ∀ u, 0 ≤ b u u) (s : ℝ) (x y : V) :
    2 * s * b x y ≤ s ^ 2 * b x x + b y y := by
  have h := hb0 (s • x - y)
  rw [forme_sub_sub hb] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  rw [hb y x] at h
  nlinarith [h]

/-- **Le terme d'ordre zéro coûte `T⁻²`** (Gloria 2011, étape 1). Soient `a` (l'énergie) et `b`
(le carré de la norme) deux formes symétriques positives avec `b ≤ C a` (Poincaré), `φ` la
solution de `a(φ, v) = ℓ(v)` et `φ_T` celle de `T⁻¹ b(φ_T, v) + a(φ_T, v) = ℓ(v)`. Pour
l'énergie `u ↦ a(u, u) - 2 ℓ(u)`, l'écart vaut `a(φ_T - φ, φ_T - φ) ∈ [0, C² a(φ, φ) / T²]`. -/
theorem energie_sub_energie_le {a b : LinearMap.BilinForm ℝ V} (ha : ∀ x y, a x y = a y x)
    (hb : ∀ x y, b x y = b y x) (ha0 : ∀ u, 0 ≤ a u u) (hb0 : ∀ u, 0 ≤ b u u) {C : ℝ}
    (hC : 0 < C) (hP : ∀ u, b u u ≤ C * a u u) {ℓ : V →ₗ[ℝ] ℝ} {T : ℝ} (hT : 0 < T)
    {φ φT : V} (hφ : ∀ v, a φ v = ℓ v) (hφT : ∀ v, T⁻¹ * b φT v + a φT v = ℓ v) :
    (a φT φT - 2 * ℓ φT) - (a φ φ - 2 * ℓ φ) = a (φT - φ) (φT - φ) ∧
      0 ≤ a (φT - φ) (φT - φ) ∧ a (φT - φ) (φT - φ) ≤ C ^ 2 * a φ φ / T ^ 2 := by
  have hid : (a φT φT - 2 * ℓ φT) - (a φ φ - 2 * ℓ φ) = a (φT - φ) (φT - φ) := by
    rw [forme_sub_sub ha, hφ φT, hφ φ]
    ring
  refine ⟨hid, ha0 _, ?_⟩
  set e := φT - φ
  -- `ψ = T (φ - φ_T)` résout `T⁻¹ b(ψ, v) + a(ψ, v) = b(φ, v)`
  set ψ := (-T) • e
  have hres : ∀ v, T⁻¹ * b ψ v + a ψ v = b φ v := fun v => by
    have e1 : a φT v = ℓ v - T⁻¹ * b φT v := by linarith [hφT v]
    simp only [ψ, e, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [e1, hφ v]
    field_simp
    ring
  have hψ : a ψ ψ = T ^ 2 * a e e := by
    simp only [ψ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  -- on teste avec `ψ` : `a(ψ, ψ) ≤ b(φ, ψ)`
  have hle : a ψ ψ ≤ b φ ψ := by
    have := hres ψ
    have : 0 ≤ T⁻¹ * b ψ ψ := mul_nonneg (inv_nonneg.mpr hT.le) (hb0 ψ)
    linarith
  -- Cauchy-Schwarz pondéré, puis Poincaré pour `ψ` et pour `φ`
  have hcs := deux_mul_forme_le hb hb0 C φ ψ
  have hPψ := hP ψ
  have haψ : a ψ ψ ≤ C * b φ φ := by
    have : C * a ψ ψ ≤ C * (C * b φ φ) := by nlinarith
    exact le_of_mul_le_mul_left (by linarith) hC
  have hee : T ^ 2 * a e e ≤ C ^ 2 * a φ φ := by
    rw [← hψ]
    calc a ψ ψ ≤ C * b φ φ := haψ
      _ ≤ C * (C * a φ φ) := by gcongr; exact hP φ
      _ = C ^ 2 * a φ φ := by ring
  rw [le_div_iff₀ (by positivity)]
  linarith

end Abstrait

/-! ### Matrices -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- L'énergie `J(x) = ½ ⟨Rx, x⟩ - ⟨F, x⟩`. -/
noncomputable def J (R : Matrix ι ι ℝ) (F x : ι → ℝ) : ℝ := (1 / 2) * (x ⬝ᵥ R *ᵥ x) - F ⬝ᵥ x

omit [DecidableEq ι] in
theorem dotProduct_mulVec_comm {R : Matrix ι ι ℝ} (hR : Rᵀ = R) (x y : ι → ℝ) :
    x ⬝ᵥ R *ᵥ y = y ⬝ᵥ R *ᵥ x := by
  rw [dotProduct_mulVec, ← hR, vecMul_transpose, hR, dotProduct_comm]

/-- La forme bilinéaire `(x, y) ↦ ⟨x, R y⟩`. -/
noncomputable def forme (R : Matrix ι ι ℝ) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x ⬝ᵥ R *ᵥ y)
    (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _)
    (fun _ _ _ => by rw [mulVec_add, dotProduct_add])
    (fun _ _ _ => by rw [mulVec_smul, dotProduct_smul])

omit [DecidableEq ι] in
@[simp] theorem forme_apply (R : Matrix ι ι ℝ) (x y : ι → ℝ) : forme R x y = x ⬝ᵥ R *ᵥ y := rfl

omit [DecidableEq ι] in
/-- **Identité (eq:energie) de la fiche.** Si `R` est symétrique et `R x* = F`,
`J(x) - J(x*) = ½ ‖x - x*‖²_R`. -/
theorem J_sub_J {R : Matrix ι ι ℝ} (hR : Rᵀ = R) {F xs : ι → ℝ} (hxs : R *ᵥ xs = F)
    (x : ι → ℝ) :
    J R F x - J R F xs = (1 / 2) * ((x - xs) ⬝ᵥ R *ᵥ (x - xs)) := by
  have h := forme_sub_sub (a := forme R) (dotProduct_mulVec_comm hR) x xs
  simp only [forme_apply] at h
  have hF : ∀ y, F ⬝ᵥ y = xs ⬝ᵥ R *ᵥ y := fun y => by
    rw [← hxs, dotProduct_comm, dotProduct_mulVec_comm hR]
  rw [J, J, h, hF x, hF xs]
  ring

/-- **Principe de Dirichlet discret** (proposition 2.2, point 3, sous forme générale) : pour `R`
définie positive, `x*` minimise `J` si et seulement si `R x* = F`. -/
theorem minimiseur_iff {R : Matrix ι ι ℝ} (hR : R.PosDef) (F xs : ι → ℝ) :
    (∀ x, J R F xs ≤ J R F x) ↔ R *ᵥ xs = F := by
  have hRt : Rᵀ = R := by
    have := hR.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hpos : ∀ y : ι → ℝ, 0 ≤ y ⬝ᵥ R *ᵥ y := fun y => by
    simpa using hR.posSemidef.dotProduct_mulVec_nonneg y
  constructor
  · intro hmin
    -- la solution `y = R⁻¹ F` de l'équation d'Euler
    set y := R⁻¹ *ᵥ F
    have hy : R *ᵥ y = F := by
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det R).mp hR.isUnit),
        one_mulVec]
    have h1 := J_sub_J hRt hy xs
    have h2 := hmin y
    have h0 : (xs - y) ⬝ᵥ R *ᵥ (xs - y) = 0 := by linarith [hpos (xs - y)]
    by_contra hne
    have hxy : xs - y ≠ 0 := fun h => hne (by rw [sub_eq_zero.mp h, hy])
    have := hR.dotProduct_mulVec_pos hxy
    simp only [star_trivial] at this
    linarith
  · intro hxs x
    have := J_sub_J hRt hxs x
    linarith [hpos (x - xs)]

/-- `J` a un unique minimiseur quand `R` est définie positive. -/
theorem existe_unique_minimiseur {R : Matrix ι ι ℝ} (hR : R.PosDef) (F : ι → ℝ) :
    ∃! xs, ∀ x, J R F xs ≤ J R F x := by
  refine ⟨R⁻¹ *ᵥ F, (minimiseur_iff hR F _).mpr ?_, fun z hz => ?_⟩
  · rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det R).mp hR.isUnit), one_mulVec]
  · have hz' := (minimiseur_iff hR F z).mp hz
    rw [← hz', mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det R).mp hR.isUnit),
      one_mulVec]

/-- **Le terme d'ordre zéro coûte `T⁻²`** (section 5 de la fiche ; Gloria 2011, (3.7)). Soit `R`
symétrique positive avec `‖x‖² ≤ C ⟨Rx, x⟩`, `φ*` la solution de `R φ* = F` et `φ_T` celle de
`(R + T⁻¹ I) φ_T = F`. Alors `0 ≤ J(φ_T) - J(φ*) ≤ C² ⟨Rφ*, φ*⟩ / (2 T²)`. -/
theorem terme_ordre_zero {R : Matrix ι ι ℝ} (hR : Rᵀ = R) (hpos : ∀ x, 0 ≤ x ⬝ᵥ R *ᵥ x)
    {C : ℝ} (hC : 0 < C) (hP : ∀ x, x ⬝ᵥ x ≤ C * (x ⬝ᵥ R *ᵥ x)) {T : ℝ} (hT : 0 < T)
    {F φ φT : ι → ℝ} (hφ : R *ᵥ φ = F) (hφT : (R + T⁻¹ • (1 : Matrix ι ι ℝ)) *ᵥ φT = F) :
    0 ≤ J R F φT - J R F φ ∧ J R F φT - J R F φ ≤ C ^ 2 * (φ ⬝ᵥ R *ᵥ φ) / (2 * T ^ 2) := by
  have hsym := dotProduct_mulVec_comm hR
  let ℓ : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => F ⬝ᵥ v
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have hId : (1 : Matrix ι ι ℝ)ᵀ = 1 := transpose_one
  have hφ' : ∀ v, forme R φ v = ℓ v := fun v => by
    simp only [forme_apply, ℓ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsym, ← hφ, dotProduct_comm]
  have hφT' : ∀ v, T⁻¹ * forme 1 φT v + forme R φT v = ℓ v := fun v => by
    simp only [forme_apply, ℓ, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec]
    rw [← hφT, add_mulVec, smul_mulVec, one_mulVec, add_dotProduct, smul_dotProduct,
      smul_eq_mul, hsym φT v, dotProduct_comm v]
    ring
  obtain ⟨-, h0, h1⟩ := energie_sub_energie_le (a := forme R) (b := forme 1) hsym
    (by simpa using dotProduct_mulVec_comm hId) hpos
    (fun u => by
      simp only [forme_apply, one_mulVec, dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)) hC
    (fun u => by simpa using hP u) hT hφ' hφT'
  have hJ := J_sub_J hR hφ φT
  simp only [forme_apply] at h0 h1
  refine ⟨by rw [hJ]; positivity, ?_⟩
  rw [hJ]
  calc 1 / 2 * ((φT - φ) ⬝ᵥ R *ᵥ (φT - φ)) ≤ 1 / 2 * (C ^ 2 * (φ ⬝ᵥ R *ᵥ φ) / T ^ 2) := by
        gcongr
    _ = C ^ 2 * (φ ⬝ᵥ R *ᵥ φ) / (2 * T ^ 2) := by ring

end DirichletDiscret
