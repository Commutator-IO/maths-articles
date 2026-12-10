import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Splines de lissage et noyaux reproduisants

Formalisation de la fiche « Splines de lissage et noyaux reproduisants » (M. Hua, décembre
2026), `splines-lissage.tex`, d'après le livre de Grace Wahba (1990). Les numéros des énoncés
sont ceux de la fiche.

## Modèles

* Un espace de Hilbert réel abstrait `E` tient lieu d'espace de fonctions. Les évaluations
  `f ↦ f(tᵢ)` sont représentées, par le théorème de Riesz, par des vecteurs `η i`, de sorte que
  `f(tᵢ) = ⟪η i, f⟫`.
* **Théorème 3.1** : on traite le cas `ℋ₀ = 0` (pas de partie non pénalisée), où la
  fonctionnelle est `J f = (1/n) ∑ (yᵢ - ⟪η i, f⟫)² + λ ‖f‖²`. On démontre l'égalité
  `J f = J (P f) + λ ‖f - P f‖²`, où `P` est la projection orthogonale sur un sous-espace qui
  contient les `η i`, ce qui ramène le problème à la dimension finie.

## Écarts avec la fiche

* Aucun énoncé de la fiche ne s'est révélé faux.

## Omis

Les exemples de noyaux (`min(s, t)`, le noyau de `W₂`), qui demandent l'espace de Sobolev ;
l'existence et l'unicité du minimum et le système linéaire du théorème 3.1 ; le
corollaire 3.2 (spline cubique naturelle) ; la validation croisée, dont seule l'algèbre de
l'identité 4.2 est vérifiée ; les exercices.
-/

namespace SplinesLissage

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-! ## 2. Noyaux reproduisants -/

/-- **Proposition 2.2** : dans un espace de Hilbert, toute forme linéaire continue a un
représentant de Riesz ; c'est l'existence de `R_t` pour l'évaluation en `t`. -/
theorem representant_riesz [CompleteSpace E] (ℓ : StrongDual ℝ E) :
    ∃ r : E, ∀ f, ⟪r, f⟫ = ℓ f :=
  ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, fun _ => InnerProductSpace.toDual_symm_apply⟩

/-- **Proposition 2.2**, point 2 : un noyau de Gram `R(tᵢ, tⱼ) = ⟪R_{tᵢ}, R_{tⱼ}⟫` est positif,
car `∑ aᵢ aⱼ R(tᵢ, tⱼ) = ‖∑ aᵢ R_{tᵢ}‖²`. -/
theorem noyau_positif {n : ℕ} (v : Fin n → E) (a : Fin n → ℝ) :
    ∑ i, ∑ j, a i * a j * ⟪v i, v j⟫ = ‖∑ i, a i • v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm (v j) (v i)]; ring

theorem noyau_positif' {n : ℕ} (v : Fin n → E) (a : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * ⟪v i, v j⟫ := by
  rw [noyau_positif]
  positivity

/-! ## 3. Le théorème de représentation -/

/-- Le sous-espace engendré par un nombre fini de représentants est de dimension finie, donc
complet : la projection orthogonale sur lui existe. -/
instance {n : ℕ} (η : Fin n → E) : FiniteDimensional ℝ (Submodule.span ℝ (Set.range η)) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range η)

/-- La fonctionnelle du lissage, quand `ℋ₀ = 0` : `J f = (1/n) ∑ (yᵢ - ⟪η i, f⟫)² + λ ‖f‖²`. -/
noncomputable def J {n : ℕ} (η : Fin n → E) (y : Fin n → ℝ) (lam : ℝ) (f : E) : ℝ :=
  (1 / n) * ∑ i, (y i - ⟪η i, f⟫) ^ 2 + lam * ‖f‖ ^ 2

/-- **Théorème 3.1**, réduction à la dimension finie : si le sous-espace `K` contient les
représentants `η i`, alors `J f = J (P f) + λ ‖f - P f‖²`, `P` étant la projection orthogonale
sur `K`. Les données ne voient que `P f`, et la partie orthogonale ne fait qu'ajouter de la
pénalité. -/
theorem J_eq_projection {n : ℕ} (η : Fin n → E) (y : Fin n → ℝ) (lam : ℝ)
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (hK : ∀ i, η i ∈ K) (f : E) :
    J η y lam f = J η y lam (K.starProjection f) + lam * ‖f - K.starProjection f‖ ^ 2 := by
  have hdata : ∀ i, ⟪η i, f⟫ = ⟪η i, K.starProjection f⟫ := fun i => by
    have h := K.starProjection_inner_eq_zero f (η i) (hK i)
    rw [inner_sub_left] at h
    rw [real_inner_comm f (η i), real_inner_comm (K.starProjection f) (η i)]
    linarith
  have horth : ⟪K.starProjection f, f - K.starProjection f⟫ = 0 := by
    rw [real_inner_comm]
    exact K.starProjection_inner_eq_zero f _ (K.starProjection_apply_mem f)
  have hpyth : ‖f‖ ^ 2 = ‖K.starProjection f‖ ^ 2 + ‖f - K.starProjection f‖ ^ 2 := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [add_sub_cancel] at this
    simpa [sq] using this
  simp only [J, hdata, hpyth]
  ring

/-- **Théorème 3.1** : pour `λ ≥ 0`, projeter sur un sous-espace contenant les représentants
ne fait pas croître la fonctionnelle. Le minimum, s'il existe, est donc dans ce sous-espace. -/
theorem J_projection_le {n : ℕ} (η : Fin n → E) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (hK : ∀ i, η i ∈ K) (f : E) :
    J η y lam (K.starProjection f) ≤ J η y lam f := by
  rw [J_eq_projection η y lam K hK f]
  nlinarith [sq_nonneg ‖f - K.starProjection f‖]

/-- **Théorème 3.1** : le cas du sous-espace engendré par les représentants, de dimension
finie. Pour `λ > 0`, l'inégalité est stricte dès que `f` n'est pas dans ce sous-espace. -/
theorem J_projection_lt {n : ℕ} (η : Fin n → E) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (f : E) (hf : f ∉ Submodule.span ℝ (Set.range η)) :
    J η y lam ((Submodule.span ℝ (Set.range η)).starProjection f) < J η y lam f := by
  set K := Submodule.span ℝ (Set.range η)
  rw [J_eq_projection η y lam K (fun i => Submodule.subset_span ⟨i, rfl⟩) f]
  have hne : f - K.starProjection f ≠ 0 := by
    intro h
    exact hf (by rw [← K.starProjection_eq_self_iff]; exact (sub_eq_zero.1 h).symm)
  have := mul_pos hlam (pow_pos (norm_pos_iff.2 hne) 2)
  linarith

/-! ## 4. La validation croisée -/

/-- **Théorème 4.2**, l'algèbre de la preuve : si la valeur ajustée en `t_k` est une fonction
affine `g` de la donnée `y_k`, de pente `a`, qui vaut `ỹ` en `ỹ` (lemme 4.1), alors
`y_k - g(y_k) = (1 - a)(y_k - ỹ)`. -/
theorem identite_ocv (g₀ a yk yt : ℝ) (hfix : g₀ + a * yt = yt) :
    yk - (g₀ + a * yk) = (1 - a) * (yk - yt) := by
  linear_combination -hfix

end SplinesLissage
