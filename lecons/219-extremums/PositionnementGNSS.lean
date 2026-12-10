import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Se positionner par satellite

Formalisation de la fiche « Se positionner par satellite » (M. Hua, décembre 2026),
`positionnement-gnss.tex`, tirée d'un TIPE de 2026 sur le GNSS. Les numéros des énoncés sont
ceux de la fiche.

## Modèles

* Les vecteurs de `ℝⁿ` sont des fonctions `Fin n → ℝ`, les matrices des `Matrix`, et
  `‖v‖² = v ⬝ᵥ v`.
* Pour le théorème du mode commun non linéaire, les positions vivent dans un espace métrique
  quelconque `E` : l'énoncé n'utilise que la distance.
* La forme de Minkowski est écrite en coordonnées sur `Fin 4 → ℝ`.

## Écarts avec la fiche

* Aucun énoncé de la fiche ne s'est révélé faux.

## Omis

L'existence d'un minimum (théorème 3.1, que l'on ne démontre que dans le sens « les équations
normales caractérisent les minimums ») ; la convergence de Gauss-Newton (théorème 3.2) ; le
corollaire 4.2 sous sa forme de majoration ; la proposition 4.3 (redondance) ; les exercices 3,
4 (problème de Wahba) et 5.
-/

namespace PositionnementGNSS

open Matrix

/-! ## 1. Le chiffre des onze kilomètres -/

/-- **Section 1.2** et **exercice 1** : avec `μ = 3,986005·10¹⁴`, `a = 26 559 800 m`,
`c = 299 792 458 m/s` et `W₀/c² = -6,9693·10⁻¹⁰`, l'avance relative de l'horloge du satellite,
cumulée sur un jour, est comprise entre `38,5` et `38,7` microsecondes, et la lumière parcourt
dans ce temps entre `11,5` et `11,6` kilomètres. -/
theorem onze_kilometres :
    let taux : ℝ := 6.9693e-10 - 3 / 2 * (3.986005e14 / (26559800 * 299792458 ^ 2))
    38.5e-6 < taux * 86400 ∧ taux * 86400 < 38.7e-6 ∧
      11500 < 299792458 * (taux * 86400) ∧ 299792458 * (taux * 86400) < 11600 := by
  norm_num

/-! ## 2. La solution de Bancroft -/

/-- La forme de Minkowski sur `ℝ⁴`. -/
def mk (a b : Fin 4 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 - a 3 * b 3

/-- **Section 2.2** : pour `u = (X, d)` et `aᵢ = (Xᵢ, Pᵢ)`,
`⟨u - aᵢ, u - aᵢ⟩ = ‖X - Xᵢ‖² - (Pᵢ - d)²`. -/
theorem mk_cone (u a : Fin 4 → ℝ) :
    mk (u - a) (u - a) =
      (u 0 - a 0) ^ 2 + (u 1 - a 1) ^ 2 + (u 2 - a 2) ^ 2 - (a 3 - u 3) ^ 2 := by
  simp only [mk, Pi.sub_apply]
  ring

/-- **Proposition 2.1**, première étape : `⟨u - a, u - a⟩ = 2λ - 2⟨a, u⟩ + 2r` avec
`λ = ⟨u, u⟩/2` et `r = ⟨a, a⟩/2`, ce qui rend le système linéaire en `u` à `λ` fixé. -/
theorem mk_developpe (u a : Fin 4 → ℝ) :
    mk (u - a) (u - a) = 2 * (mk u u / 2) - 2 * mk a u + 2 * (mk a a / 2) := by
  simp only [mk, Pi.sub_apply]
  ring

/-- **Proposition 2.1**, seconde étape : pour `u = λ p + q`, la condition `⟨u, u⟩ = 2λ` est le
trinôme `⟨p, p⟩ λ² + 2(⟨p, q⟩ - 1) λ + ⟨q, q⟩ = 0`. -/
theorem trinome_bancroft (p q : Fin 4 → ℝ) (lam : ℝ) :
    mk (lam • p + q) (lam • p + q) = 2 * lam ↔
      mk p p * lam ^ 2 + 2 * (mk p q - 1) * lam + mk q q = 0 := by
  have : mk (lam • p + q) (lam • p + q) = mk p p * lam ^ 2 + 2 * mk p q * lam + mk q q := by
    simp only [mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this]
  constructor <;> intro h <;> linarith

/-! ## 3. Moindres carrés -/

/-- **Théorème 3.1** : une solution des équations normales `Hᵀ(Hu - y) = 0` minimise
`‖Hv - y‖²`. -/
theorem moindres_carres {n p : ℕ} (H : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (u : Fin p → ℝ) (hu : Hᵀ *ᵥ (H *ᵥ u - y) = 0) (v : Fin p → ℝ) :
    (H *ᵥ u - y) ⬝ᵥ (H *ᵥ u - y) ≤ (H *ᵥ v - y) ⬝ᵥ (H *ᵥ v - y) := by
  set r := H *ᵥ u - y
  set w := v - u
  have hv : H *ᵥ v - y = r + H *ᵥ w := by
    simp only [r, w, Matrix.mulVec_sub]
    abel
  have hcross : (H *ᵥ w) ⬝ᵥ r = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hu, zero_dotProduct]
  have hpos : 0 ≤ (H *ᵥ w) ⬝ᵥ (H *ᵥ w) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [hv, add_dotProduct, dotProduct_add, dotProduct_add, hcross,
    dotProduct_comm r (H *ᵥ w), hcross]
  linarith

/-! ## 4. Le mode commun -/

/-- La fonctionnelle des moindres carrés non linéaires, pour des satellites en `S i` dans un
espace métrique `E`. -/
noncomputable def Phi {E : Type*} [MetricSpace E] {n : ℕ} (S : Fin n → E) (P : Fin n → ℝ)
    (X : E) (d : ℝ) : ℝ :=
  ∑ i, (P i - dist (S i) X - d) ^ 2

theorem Phi_translate {E : Type*} [MetricSpace E] {n : ℕ} (S : Fin n → E) (P : Fin n → ℝ)
    (δ : ℝ) (X : E) (d : ℝ) : Phi S (fun i => P i + δ) X (d + δ) = Phi S P X d := by
  simp only [Phi]
  congr 1
  ext i
  ring

/-- **Théorème 4.1** (mode commun) : `(X, d)` minimise `Φ_P` si et seulement si `(X, d + δ)`
minimise `Φ_{P + δ𝟙}`. La position calculée ne dépend pas d'une erreur commune. -/
theorem mode_commun {E : Type*} [MetricSpace E] {n : ℕ} (S : Fin n → E) (P : Fin n → ℝ)
    (δ : ℝ) (X : E) (d : ℝ) :
    (∀ Y e, Phi S P X d ≤ Phi S P Y e) ↔
      (∀ Y e, Phi S (fun i => P i + δ) X (d + δ) ≤ Phi S (fun i => P i + δ) Y e) := by
  constructor
  · intro h Y e
    have h2 := Phi_translate S P δ Y (e - δ)
    rw [sub_add_cancel] at h2
    rw [Phi_translate, h2]
    exact h Y (e - δ)
  · intro h Y e
    have := h Y (e + δ)
    rwa [Phi_translate, Phi_translate] at this

/-- **Section 4.2**, forme linéaire : si la dernière colonne de `H` est `𝟙` et si `u` résout les
équations normales pour `y`, alors `u + δ e₄` les résout pour `y + δ𝟙`. -/
theorem mode_commun_lineaire {n : ℕ} (H : Matrix (Fin n) (Fin 4) ℝ) (hH : ∀ i, H i 3 = 1)
    (y : Fin n → ℝ) (u : Fin 4 → ℝ) (hu : (Hᵀ * H) *ᵥ u = Hᵀ *ᵥ y) (δ : ℝ) :
    (Hᵀ * H) *ᵥ (u + δ • Pi.single 3 1) = Hᵀ *ᵥ (y + δ • fun _ => 1) := by
  have hcol : H *ᵥ Pi.single 3 1 = fun _ => 1 := by
    rw [mulVec_single_one]
    ext i
    exact hH i
  rw [mulVec_add, mulVec_smul, hu, ← mulVec_mulVec, hcol, mulVec_add, mulVec_smul]

/-- **Corollaire 4.2** : si `HᵀH` est inversible, la solution pour `y + δ𝟙` a la même position
(trois premières composantes) que la solution pour `y`. -/
theorem position_inchangee {n : ℕ} (H : Matrix (Fin n) (Fin 4) ℝ) (hH : ∀ i, H i 3 = 1)
    (hinv : IsUnit (Hᵀ * H)) (y : Fin n → ℝ) (u u' : Fin 4 → ℝ)
    (hu : (Hᵀ * H) *ᵥ u = Hᵀ *ᵥ y) (δ : ℝ)
    (hu' : (Hᵀ * H) *ᵥ u' = Hᵀ *ᵥ (y + δ • fun _ => 1)) :
    u' = u + δ • Pi.single 3 1 :=
  mulVec_injective_iff_isUnit.mpr hinv (by rw [hu', mode_commun_lineaire H hH y u hu δ])

/-! ## Exercice 2 : l'équation de Kepler -/

/-- **Exercice 2** : pour `0 ≤ e < 1`, l'équation de Kepler `E - e sin E = M` a une unique
solution, point fixe de l'application contractante `E ↦ M + e sin E`. -/
theorem kepler (e M : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) : ∃! E, E - e * Real.sin E = M := by
  have hK : ContractingWith (⟨e, he0⟩ : NNReal) (fun E => M + e * Real.sin E) := by
    refine ⟨NNReal.coe_lt_coe.mp (by exact he1), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have h := Real.lipschitzWith_sin.dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h ⊢
    rw [show M + e * Real.sin x - (M + e * Real.sin y) = e * (Real.sin x - Real.sin y) by ring,
      abs_mul, abs_of_nonneg he0]
    exact mul_le_mul_of_nonneg_left h he0
  refine ⟨ContractingWith.fixedPoint _ hK, ?_, fun E hE => ?_⟩
  · have h := ContractingWith.fixedPoint_isFixedPt (f := fun E => M + e * Real.sin E) hK
    simp only [Function.IsFixedPt] at h
    linarith
  · apply ContractingWith.fixedPoint_unique hK
    show M + e * Real.sin E = E
    linarith

end PositionnementGNSS
