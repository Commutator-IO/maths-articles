import Mathlib.Analysis.Complex.Basic

/-!
# Le problème de Napoléon

Formalisation de la fiche « Le problème de Napoléon » (M. Hua, décembre 2026),
`probleme-napoleon.tex`. Les numéros des énoncés sont ceux de la fiche.

## Modèles

* Le plan est `ℂ`, et l'inversion de centre `a` et de rayon `r` est
  `z ↦ a + r² / conj (z - a)`, définie hors de `a`.
* Pour la construction de Napoléon, on place l'origine au point `a` du cercle donné, de sorte
  que l'inversion auxiliaire est `z ↦ R² / conj z`.
* Une homographie est donnée par ses quatre coefficients ; on ne passe pas au quotient
  `PGL₂(ℂ)`.

## Écarts avec la fiche

* La fiche raisonne avec les intersections de cercles : « les cercles de centres `b` et `b'`
  se recoupent en `c` ». Le fichier démontre que le point `c = ι(o)` est bien sur ces deux
  cercles, et que `o = ι(c)` est sur les cercles de centres `d` et `d'` ; il ne démontre pas
  que deux cercles distincts ont au plus deux points communs, qui identifie ces points aux
  seconds points d'intersection.

## Omis

Les lemmes 2.3 et 2.4 sous leur forme synthétique, l'image des cercles généralisés
(proposition 2.2, point 3), le théorème 3.1 dans le sens « toute homographie est produit
d'inversions », la section 4 et les exercices.
-/

namespace ProblemeNapoleon

open ComplexConjugate

/-- L'inversion de centre `a` et de rayon `r`. -/
noncomputable def inv (a : ℂ) (r : ℝ) (z : ℂ) : ℂ := a + (r : ℂ) ^ 2 / conj (z - a)

/-- **Proposition 2.2**, point 1 : l'inversion est involutive. -/
theorem inv_inv (a : ℂ) (r : ℝ) (hr : r ≠ 0) (z : ℂ) (hz : z ≠ a) :
    inv a r (inv a r z) = z := by
  have hz' : conj (z - a) ≠ 0 := by
    rw [map_ne_zero]; exact sub_ne_zero.mpr hz
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [inv, add_sub_cancel_left, map_div₀, map_pow, Complex.conj_ofReal,
    Complex.conj_conj]
  field_simp
  ring

/-- **Section 2.1** : l'inversion multiplie les distances au centre par `r² / |z - a|²`, de sorte
que `|ι(z) - a| · |z - a| = r²`. -/
theorem norm_inv_mul (a : ℂ) (r : ℝ) (z : ℂ) (hz : z ≠ a) :
    ‖inv a r z - a‖ * ‖z - a‖ = r ^ 2 := by
  have h : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  simp only [inv, add_sub_cancel_left, norm_div, Complex.norm_conj, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp

/-- **Remarque 2.5** : le calcul qui fonde la construction. L'origine est au point `a` du cercle
donné, qui a pour centre `o` ; si `b` est sur le cercle auxiliaire `𝒞(0, R)` et sur le cercle
donné, alors l'inverse `R² / ō` du centre est à la distance `R` de `b`. -/
theorem cle (o b : ℂ) (R : ℝ) (ho : o ≠ 0) (hb : ‖b‖ = R) (hbo : ‖b - o‖ = ‖o‖) :
    ‖b - (R : ℂ) ^ 2 / conj o‖ = R := by
  have hR : (R : ℂ) ^ 2 = b * conj b := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hb]
    push_cast
    ring
  have hco : conj o ≠ 0 := by rwa [map_ne_zero]
  have h : b - (R : ℂ) ^ 2 / conj o = b * conj (o - b) / conj o := by
    rw [hR, map_sub]
    field_simp
  have hno : ‖o‖ ≠ 0 := norm_ne_zero_iff.mpr ho
  rw [h, norm_div, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_sub_rev, hbo, hb]
  field_simp

/-- **Théorème 1.1** (construction de Napoléon), sous la forme démontrée dans la fiche :
avec `c = ι(o)`, le point `c` est à la distance `R` de tout point `b` commun à `𝒞(0, R)` et au
cercle donné (étape 2), et le centre `o = ι(c)` est à la distance `R` de tout point `d` commun à
`𝒞(0, R)` et au cercle de centre `c` passant par l'origine (étape 4). -/
theorem napoleon (o : ℂ) (R : ℝ) (ho : o ≠ 0) (hR : R ≠ 0) :
    let c := (R : ℂ) ^ 2 / conj o
    (∀ b : ℂ, ‖b‖ = R → ‖b - o‖ = ‖o‖ → ‖b - c‖ = R) ∧
      (∀ d : ℂ, ‖d‖ = R → ‖d - c‖ = ‖c‖ → ‖d - o‖ = R) := by
  intro c
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hR0
  have hco : conj o ≠ 0 := by rwa [map_ne_zero]
  have hc : c ≠ 0 := div_ne_zero hR2 hco
  have hcc : (R : ℂ) ^ 2 / conj c = o := by
    simp only [c, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_conj]
    field_simp
  refine ⟨fun b hb hbo => cle o b R ho hb hbo, fun d hd hdc => ?_⟩
  have := cle c d R hc hd hdc
  rwa [hcc] at this

/-- **Section 3.1** : la composée de deux inversions, de centres `a`, `b` et de rayons `r`, `s`,
est l'homographie `z ↦ (α z + β) / (γ z + δ)` donnée par la fiche. -/
theorem inv_comp_inv (a b : ℂ) (r s : ℝ) (z : ℂ) (hz : z ≠ b)
    (hd : (conj b - conj a) * (z - b) + (s : ℂ) ^ 2 ≠ 0) :
    inv a r (inv b s z) =
      ((a * (conj b - conj a) + (r : ℂ) ^ 2) * z +
          (a * (s : ℂ) ^ 2 - (r : ℂ) ^ 2 * b - a * b * (conj b - conj a))) /
        ((conj b - conj a) * z + ((s : ℂ) ^ 2 - b * (conj b - conj a))) := by
  have hzb : z - b ≠ 0 := sub_ne_zero.mpr hz
  have key : conj (inv b s z - a) = ((conj b - conj a) * (z - b) + (s : ℂ) ^ 2) / (z - b) := by
    simp only [inv, map_sub, map_add, map_div₀, map_pow, Complex.conj_ofReal,
      Complex.conj_conj]
    field_simp
    ring
  rw [inv, key, show (conj b - conj a) * z + ((s : ℂ) ^ 2 - b * (conj b - conj a)) =
    (conj b - conj a) * (z - b) + (s : ℂ) ^ 2 by ring, eq_div_iff hd]
  field_simp
  ring

/-- **Section 3.1** : le déterminant de la composée de deux inversions vaut `r² s²`, non nul. -/
theorem det_inv_comp_inv (a b : ℂ) (r s : ℝ) :
    (a * (conj b - conj a) + (r : ℂ) ^ 2) * ((s : ℂ) ^ 2 - b * (conj b - conj a)) -
        (a * (s : ℂ) ^ 2 - (r : ℂ) ^ 2 * b - a * b * (conj b - conj a)) * (conj b - conj a) =
      (r : ℂ) ^ 2 * (s : ℂ) ^ 2 := by
  ring

/-- **Proposition 3.2** : une homographie qui fixe trois points distincts de `ℂ` est l'identité,
c'est-à-dire `c = 0`, `b = 0` et `a = d`. -/
theorem rigide (a b c d z₁ z₂ z₃ : ℂ) (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃)
    (f₁ : a * z₁ + b = z₁ * (c * z₁ + d)) (f₂ : a * z₂ + b = z₂ * (c * z₂ + d))
    (f₃ : a * z₃ + b = z₃ * (c * z₃ + d)) : c = 0 ∧ b = 0 ∧ a = d := by
  have e₁₂ : (z₁ - z₂) * (c * (z₁ + z₂) + (d - a)) = 0 := by linear_combination f₂ - f₁
  have e₁₃ : (z₁ - z₃) * (c * (z₁ + z₃) + (d - a)) = 0 := by linear_combination f₃ - f₁
  have g₁₂ := (mul_eq_zero.mp e₁₂).resolve_left (sub_ne_zero.mpr h₁₂)
  have g₁₃ := (mul_eq_zero.mp e₁₃).resolve_left (sub_ne_zero.mpr h₁₃)
  have hc : c * (z₂ - z₃) = 0 := by linear_combination g₁₂ - g₁₃
  have c0 : c = 0 := (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr h₂₃)
  have ad : a = d := by
    rw [c0] at g₁₂
    linear_combination -g₁₂
  refine ⟨c0, ?_, ad⟩
  rw [c0, ad] at f₁
  linear_combination f₁

end ProblemeNapoleon
