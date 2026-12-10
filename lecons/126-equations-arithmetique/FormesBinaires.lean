import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Set.Insert

/-!
# Formes quadratiques binaires et composition de Gauss

Formalisation de la fiche « Formes quadratiques binaires et composition de Gauss » (M. Hua,
décembre 2026), `formes-quadratiques-binaires.tex`. Les numéros des énoncés sont ceux de la
fiche.

## Modèles

* La forme `[a, b, c]` est le polynôme `ev a b c x y = a x² + b x y + c y²` ; un triplet
  `(a, b, c) : ℤ × ℤ × ℤ` la désigne.
* `Equiv f g` : il existe `(α, β, γ, δ)` de déterminant `1` tel que
  `g(x, y) = f(α x + β y, γ x + δ y)` pour tous `x, y`.

## Écarts avec la fiche

* Le théorème 2.2 est démontré sous la forme faible `|b| ≤ a ≤ c` (sans la convention de bord
  ni l'unicité), ce qui suffit au corollaire 2.4.

## Omis

L'unicité de la forme réduite ; l'énumération des formes réduites de discriminant `-1180` ;
le fait que la composition soit bien définie sur les classes (le groupe `C(Δ)`), admis dans la
fiche comme chez Gauss ; les exercices.
-/

namespace FormesBinaires

/-- La valeur de la forme `[a, b, c]` en `(x, y)`. -/
def ev (a b c x y : ℤ) : ℤ := a * x ^ 2 + b * x * y + c * y ^ 2

/-- Équivalence propre : `g = f ∘ M` pour une matrice `M` de `SL₂(ℤ)`. -/
def Equiv (f g : ℤ × ℤ × ℤ) : Prop :=
  ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧
    ∀ x y, ev g.1 g.2.1 g.2.2 x y = ev f.1 f.2.1 f.2.2 (α * x + β * y) (γ * x + δ * y)

theorem Equiv.trans {f g h : ℤ × ℤ × ℤ} (hfg : Equiv f g) (hgh : Equiv g h) : Equiv f h := by
  obtain ⟨α, β, γ, δ, hd, hg⟩ := hfg
  obtain ⟨α', β', γ', δ', hd', hh⟩ := hgh
  refine ⟨α * α' + β * γ', α * β' + β * δ', γ * α' + δ * γ', γ * β' + δ * δ',
    by linear_combination (α' * δ' - β' * γ') * hd + hd', fun x y => ?_⟩
  rw [hh, hg]
  simp only [ev]
  ring

theorem Equiv.symm {f g : ℤ × ℤ × ℤ} (hfg : Equiv f g) : Equiv g f := by
  obtain ⟨α, β, γ, δ, hd, hg⟩ := hfg
  refine ⟨δ, -β, -γ, α, by linear_combination hd, fun x y => ?_⟩
  rw [hg]
  have h1 : α * (δ * x + -β * y) + β * (-γ * x + α * y) = x := by linear_combination x * hd
  have h2 : γ * (δ * x + -β * y) + δ * (-γ * x + α * y) = y := by linear_combination y * hd
  rw [h1, h2]

/-- **Proposition 1.1** : une forme représente tout ce que représente une forme équivalente. -/
theorem represente_of_equiv {f g : ℤ × ℤ × ℤ} (hfg : Equiv f g) {m : ℤ}
    (hm : ∃ x y, ev g.1 g.2.1 g.2.2 x y = m) : ∃ x y, ev f.1 f.2.1 f.2.2 x y = m := by
  obtain ⟨α, β, γ, δ, -, hg⟩ := hfg
  obtain ⟨x, y, h⟩ := hm
  exact ⟨α * x + β * y, γ * x + δ * y, by rw [← hg]; exact h⟩

/-! ## 1. L'identité de Brahmagupta -/

/-- **Section 1.1** : le produit de deux nombres de la forme `x² + n y²` en est encore un. -/
theorem brahmagupta (n x y z w : ℤ) :
    (x ^ 2 + n * y ^ 2) * (z ^ 2 + n * w ^ 2) = (x * z - n * y * w) ^ 2 + n * (x * w + y * z) ^ 2 := by
  ring

/-! ## 2. Réduction -/

/-- **Théorème 2.2**, existence (forme faible) : toute forme définie positive est équivalente à
une forme `[a', b', c']` de même discriminant avec `|b'| ≤ a' ≤ c'`. La preuve suit la fiche :
une translation `T^k` ramène `b` dans `]-a, a]`, puis `S` échange `a` et `c` si `c < a`. -/
theorem exists_reduite : ∀ (n : ℕ) (a b c : ℤ), a.toNat = n → 0 < a → b ^ 2 - 4 * a * c < 0 →
    ∃ a' b' c', Equiv (a, b, c) (a', b', c') ∧ |b'| ≤ a' ∧ a' ≤ c' ∧
      b' ^ 2 - 4 * a' * c' = b ^ 2 - 4 * a * c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c hn ha hΔ
  set k := (a - b) / (2 * a)
  have hT : Equiv (a, b, c) (a, b + 2 * a * k, a * k ^ 2 + b * k + c) :=
    ⟨1, k, 0, 1, by ring, fun x y => by simp only [ev]; ring⟩
  have h2a : 0 < 2 * a := by linarith
  have hr := Int.emod_add_mul_ediv (a - b) (2 * a)
  have hr0 := Int.emod_nonneg (a - b) h2a.ne'
  have hr1 := Int.emod_lt_of_pos (a - b) h2a
  have habs : |b + 2 * a * k| ≤ a := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdisc : (b + 2 * a * k) ^ 2 - 4 * a * (a * k ^ 2 + b * k + c) = b ^ 2 - 4 * a * c := by ring
  by_cases hac : a ≤ a * k ^ 2 + b * k + c
  · exact ⟨_, _, _, hT, habs, hac, hdisc⟩
  · rw [not_le] at hac
    set c₁ := a * k ^ 2 + b * k + c
    set b₁ := b + 2 * a * k
    have hc₁ : 0 < c₁ := by nlinarith [sq_nonneg b₁]
    have hS : Equiv (a, b₁, c₁) (c₁, -b₁, a) :=
      ⟨0, -1, 1, 0, by ring, fun x y => by simp only [ev]; ring⟩
    obtain ⟨a', b', c', hE, h1, h2, h3⟩ :=
      ih c₁.toNat (by omega) c₁ (-b₁) a rfl hc₁ (by nlinarith)
    exact ⟨a', b', c', hT.trans (hS.trans hE), h1, h2, by rw [h3, ← hdisc]; ring⟩

/-- **Théorème 2.2**, majoration : une forme réduite vérifie `3 a² ≤ |Δ|`. -/
theorem majoration {a b c : ℤ} (hb : |b| ≤ a) (hac : a ≤ c) : 3 * a ^ 2 ≤ 4 * a * c - b ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hb
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ a - b) (by linarith : (0 : ℤ) ≤ a + b)]

/-- La seule forme vérifiant `|b| ≤ a ≤ c` de discriminant `-4` est `x² + y²`. -/
theorem reduite_moins_quatre {a b c : ℤ} (hb : |b| ≤ a) (hac : a ≤ c)
    (hd : b ^ 2 - 4 * a * c = -4) : a = 1 ∧ b = 0 ∧ c = 1 := by
  have hm := majoration hb hac
  obtain ⟨h1, h2⟩ := abs_le.mp hb
  have ha1 : a ≤ 1 := by nlinarith
  have ha0 : 0 ≤ a := by linarith
  interval_cases a
  · have : b = 0 := by omega
    subst this
    linarith
  · interval_cases b <;> omega

/-- **Corollaire 2.4** (Fermat), par la réduction : un nombre premier `p ≡ 1 [4]` est somme de
deux carrés. -/
theorem deux_carres (p : ℕ) [hp : Fact p.Prime] (h4 : p % 4 = 1) :
    ∃ x y : ℤ, x ^ 2 + y ^ 2 = p := by
  obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
  set u : ℤ := (y.val : ℤ)
  have hu : (((u ^ 2 + 1 : ℤ)) : ZMod p) = 0 := by
    simp only [u]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hy]
    ring
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hu
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hd : (2 * u) ^ 2 - 4 * (p : ℤ) * c = -4 := by linear_combination 4 * hc
  obtain ⟨a', b', c', hE, h1, h2, h3⟩ :=
    exists_reduite _ p (2 * u) c rfl hp0 (by rw [hd]; norm_num)
  obtain ⟨rfl, rfl, rfl⟩ := reduite_moins_quatre h1 h2 (by rw [h3, hd])
  obtain ⟨x, y, hxy⟩ := represente_of_equiv hE.symm (m := p) ⟨1, 0, by simp [ev]⟩
  exact ⟨x, y, by simpa [ev] using hxy⟩

/-! ## 3. La composition -/

/-- **Proposition 3.1** (Dirichlet) : l'identité de composition des formes unies. -/
theorem dirichlet (a₁ a₂ B C x y z w : ℤ) :
    ev a₁ B (a₂ * C) x y * ev a₂ B (a₁ * C) z w =
      ev (a₁ * a₂) B C (x * z - C * y * w) (a₁ * x * w + a₂ * y * z + B * y * w) := by
  simp only [ev]
  ring

/-- **Section 3.2**, le calcul de Gauss : les substitutions qui mènent aux formes unies, puis la
réduction de la composée. -/
theorem gauss_unies :
    Equiv (16, 6, 19) (19, 146, 296) ∧ Equiv (8, 2, 37) (8, 146, 703) ∧
      Equiv (152, 146, 37) (8, -2, 37) :=
  ⟨⟨0, -1, 1, 4, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨1, 9, 0, 1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨-1, 0, 2, -1, by norm_num, fun x y => by simp only [ev]; ring⟩⟩

/-- **Proposition 3.2**, le calcul de Germain : composer `[16, -6, 19]`, opposée de `[16, 6, 19]`,
avec `[8, 2, 37]` donne `[13, -4, 23]`. -/
theorem germain_unies :
    Equiv (16, -6, 19) (19, 82, 104) ∧ Equiv (8, 2, 37) (8, 82, 247) ∧
      Equiv (152, 82, 13) (13, -4, 23) :=
  ⟨⟨0, -1, 1, 2, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨1, 5, 0, 1, by norm_num, fun x y => by simp only [ev]; ring⟩,
    ⟨0, -1, 1, 3, by norm_num, fun x y => by simp only [ev]; ring⟩⟩

/-- **Section 4.1** : les deux produits du feuillet, écrits comme compositions au sens de Gauss
(des formes bilinéaires `X`, `Y` telles que `f(x, y) g(z, w) = F(X, Y)`). -/
theorem deux_produits (x y z w : ℤ) :
    ev 16 6 19 x y * ev 8 2 37 z w =
        ev 8 (-2) 37 (-4 * x * z - x * w - y * z + 9 * y * w) (-4 * x * w - 2 * y * z - y * w) ∧
      ev 16 6 19 x y * ev 8 2 37 z w =
        ev 13 (-4) 23 (-2 * x * z + 5 * x * w - 3 * y * z - 4 * y * w)
          (-2 * x * z - 3 * x * w + y * z - 5 * y * w) := by
  constructor <;> (simp only [ev]; ring)

/-- **Exemple 2.5** : `[13, -4, 23]` ne représente pas `8`. -/
theorem ne_represente_pas_huit (x y : ℤ) : ev 13 (-4) 23 x y ≠ 8 := by
  intro h
  simp only [ev] at h
  have h1 : (13 * x - 2 * y) ^ 2 + 295 * y ^ 2 = 104 := by linear_combination 13 * h
  have hy : -1 < y ∧ y < 1 := by constructor <;> nlinarith [sq_nonneg (13 * x - 2 * y)]
  obtain rfl : y = 0 := by omega
  rcases (by omega : x ≤ -1 ∨ x = 0 ∨ 1 ≤ x) with hx | rfl | hx <;> nlinarith

/-- **Exemple 2.5** : les résultats de Gauss et de Germain ne sont pas équivalents. -/
theorem gauss_germain_distincts :
    ¬ Equiv (8, -2, 37) (13, -4, 23) ∧ ¬ Equiv (13, -4, 23) (8, -2, 37) := by
  constructor
  · intro h
    obtain ⟨x, y, hxy⟩ := represente_of_equiv h.symm (m := 8) ⟨1, 0, by simp [ev]⟩
    exact ne_represente_pas_huit x y hxy
  · intro h
    obtain ⟨x, y, hxy⟩ := represente_of_equiv h (m := 8) ⟨1, 0, by simp [ev]⟩
    exact ne_represente_pas_huit x y hxy

/-! ## 4. L'objection de Germain -/

/-- **Proposition 4.1** : dans un groupe abélien, les paires `{KL, K⁻¹L⁻¹}` et `{KL⁻¹, K⁻¹L}`
coïncident si et seulement si `K` ou `L` est d'ordre `1` ou `2`. -/
theorem deux_paires {G : Type*} [CommGroup G] (K L : G) :
    ({K * L, K⁻¹ * L⁻¹} : Set G) = {K * L⁻¹, K⁻¹ * L} ↔ K ^ 2 = 1 ∨ L ^ 2 = 1 := by
  rw [Set.pair_eq_pair_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · right
      rw [sq]
      exact eq_inv_iff_mul_eq_one.mp (mul_left_cancel h)
    · left
      rw [sq]
      exact eq_inv_iff_mul_eq_one.mp (mul_right_cancel h)
  · rintro (h | h)
    · have hK : K⁻¹ = K := inv_eq_of_mul_eq_one_right (by rwa [sq] at h)
      right
      rw [hK]
      exact ⟨rfl, rfl⟩
    · have hL : L⁻¹ = L := inv_eq_of_mul_eq_one_right (by rwa [sq] at h)
      left
      rw [hL]
      exact ⟨rfl, rfl⟩

end FormesBinaires
