/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Hong Haomiao (dumbjack).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Function Set Polynomial

namespace Erdos707

/-- A set `D ⊆ ℕ` is a **perfect difference set** modulo `n` if every nonzero element of `ZMod n`
can be written uniquely as `a - b` (mod `n`) for distinct `a, b ∈ D`. -/
def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop :=
  D.offDiag.BijOn (fun (a, b) => (a - b : ZMod n)) {x : ZMod n | x ≠ 0}

section SingerProof

private lemma card_sub_one_pos {q : ℕ} (hq : 2 ≤ q) : 0 < q - 1 := by omega

/-- Existence of a degree-3 extension `F ↪ E` of finite fields with `|F| = q` and `|E| = q^3`. -/
private lemma exists_cubic_field_ext (r k : ℕ) [Fact r.Prime] (hk : 0 < k) :
    let F := GaloisField r k
    let E := GaloisField r (3 * k)
    Nonempty (F →+* E) := by
  classical
  intro F E
  let q := r ^ k
  have : Fintype F := Fintype.ofFinite F
  have : Fintype E := Fintype.ofFinite E
  have hF_card : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card r k hk.ne']
  have hE_card : Fintype.card E = q ^ 3 := by
    have hk3 : 3 * k ≠ 0 := by omega
    rw [← Nat.card_eq_fintype_card, GaloisField.card r (3 * k) hk3]
    change r ^ (3 * k) = (r ^ k) ^ 3
    rw [← pow_mul, mul_comm]
  have hr_pos : 0 < r := (Fact.out : r.Prime).pos
  have hq_ge2 : 2 ≤ q := by
    have hr2 : 2 ≤ r := (Fact.out : r.Prime).two_le
    exact le_trans hr2 (Nat.le_self_pow hk.ne' r)
  -- `X^q - X` splits in `E` since `q - 1 ∣ q^3 - 1`.
  have hq3_ge1 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
  have hq_ge1 : 1 ≤ q := by omega
  have h_splits : Splits ((X ^ q - X : Polynomial (ZMod r)).map (algebraMap (ZMod r) E)) := by
    have hdvd_nat : q - 1 ∣ q ^ 3 - 1 := by
      refine ⟨q ^ 2 + q + 1, ?_⟩
      have hmul : (q - 1) * (q ^ 2 + q + 1) = q ^ 3 - 1 := by
        zify [hq_ge1, hq3_ge1]
        ring
      exact hmul.symm
    have h_dvd : (X ^ q - X : Polynomial E) ∣ (X ^ (q ^ 3) - X : Polynomial E) := by
      have h1 : (X ^ (q - 1) - 1 : Polynomial E) ∣ (X ^ (q ^ 3 - 1) - 1 : Polynomial E) := by
        obtain ⟨t, ht⟩ := hdvd_nat
        have hsub := sub_dvd_pow_sub_pow (X ^ (q - 1) : Polynomial E) 1 t
        rw [one_pow, ← pow_mul, ← ht] at hsub
        exact hsub
      have eq1 : (X ^ q - X : Polynomial E) = X * (X ^ (q - 1) - 1) := by
        rw [mul_sub, mul_one, ← pow_succ']
        congr 2; exact (Nat.sub_add_cancel hq_ge1).symm
      have eq2 : (X ^ (q ^ 3) - X : Polynomial E) = X * (X ^ (q ^ 3 - 1) - 1) := by
        rw [mul_sub, mul_one, ← pow_succ']
        congr 2; exact (Nat.sub_add_cancel hq3_ge1).symm
      rw [eq1, eq2]
      exact mul_dvd_mul_left X h1
    have h_splits_E : Splits (X ^ (q ^ 3) - X : Polynomial E) := by
      have := FiniteField.splits_X_pow_card_sub_X r (K := E)
      rw [hE_card] at this
      simpa using this
    have h_map : (X ^ q - X : Polynomial (ZMod r)).map (algebraMap (ZMod r) E) = X ^ q - X := by
      simp
    rw [h_map]
    exact Splits.of_dvd h_splits_E (by
      intro h0
      have hq3_gt1 : 1 < q ^ 3 := by
        calc 1 < q := by omega
          _ ≤ q ^ 3 := Nat.le_self_pow (by omega) q
      have hd : (X ^ (q ^ 3) - X : Polynomial E).natDegree = q ^ 3 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow (q ^ 3)
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hq3_gt1
      rw [h0, Polynomial.natDegree_zero] at hd; omega) h_dvd
  have hSF : IsSplittingField (ZMod r) F (X ^ (r ^ k) - X : Polynomial (ZMod r)) := by
    have : IsSplittingField (ZMod r) F (X ^ Fintype.card F - X : Polynomial (ZMod r)) :=
      inferInstance
    rwa [hF_card] at this
  exact ⟨(IsSplittingField.lift F (X ^ (r ^ k) - X : Polynomial (ZMod r)) h_splits).toRingHom⟩

/-- Every element of a 3-dimensional field extension `E/F` not in `F` has `1, a, a^2` linearly
independent over `F`. -/
private lemma linIndep_one_a_a_sq {F E : Type*} [Field F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 3) (a : E) (ha : a ∉ Set.range (algebraMap F E)) :
    LinearIndependent F ![1, a, a ^ 2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Algebra.smul_def, mul_one] at hc
  -- `a` is a root of `c 2 * X^2 + c 1 * X + c 0` over `F`.
  by_contra hne
  push Not at hne
  have h_not_all : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    fin_cases i <;> simp_all
  by_cases hc2 : c 2 = 0
  · -- Linear dependence `c 0 + c 1 * a = 0` contradicts `a ∉ range (algebraMap F E)`.
    simp only [hc2, map_zero, zero_mul, add_zero] at hc
    by_cases hc1 : c 1 = 0
    · simp only [hc1, map_zero, zero_mul, add_zero, map_eq_zero] at hc
      rcases h_not_all with h | h | h <;> contradiction
    · apply ha
      refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
      have hc1' : (algebraMap F E) (c 1) ≠ 0 := by rwa [ne_eq, map_eq_zero]
      rw [map_mul, map_neg, map_inv₀]
      field_simp [hc1']
      linear_combination -hc
  · -- Quadratic minimal polynomial would give `[F(a) : F] ≤ 2`, contradicting `[E : F] = 3`.
    let q : Polynomial F := C (c 2) * X ^ 2 + C (c 1) * X + C (c 0)
    have hq_ne : q ≠ 0 := by
      intro h0
      have := congr_arg (fun p => p.coeff 2) h0
      simp [q, coeff_X_pow] at this
      exact hc2 this
    have hq_eval : Polynomial.aeval a q = 0 := by
      simp [q]
      ring_nf at hc ⊢
      exact hc
    have hq_deg : q.natDegree ≤ 2 := by
      dsimp [q]
      compute_degree!
    have h_int : IsIntegral F a := by
      refine ⟨C (c 2)⁻¹ * q, ?_, ?_⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        have hlc : q.leadingCoeff = c 2 := by
          have h_d2 : (C (c 2) * X ^ 2 : Polynomial F).degree = 2 := by
            rw [Polynomial.degree_C_mul_X_pow 2 hc2]; norm_num
          have h_d1 : (C (c 1) * X : Polynomial F).degree < 2 := by
            calc (C (c 1) * X : Polynomial F).degree ≤ (C (c 1)).degree + X.degree :=
                  Polynomial.degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
              _ < 2 := by norm_num
          have h_d0 : (C (c 0) : Polynomial F).degree < 2 := by
            calc (C (c 0) : Polynomial F).degree ≤ 0 := Polynomial.degree_C_le
              _ < 2 := by norm_num
          have h1 : (C (c 2) * X ^ 2 + C (c 1) * X).leadingCoeff = c 2 := by
            rw [Polynomial.leadingCoeff_add_of_degree_lt' (by rwa [h_d2])]
            exact Polynomial.leadingCoeff_C_mul_X_pow (c 2) 2
          have h_d12 : (C (c 2) * X ^ 2 + C (c 1) * X).degree = 2 := by
            rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [h_d2]), h_d2]
          dsimp [q]
          rw [Polynomial.leadingCoeff_add_of_degree_lt' (by rwa [h_d12])]
          exact h1
        rw [hlc, inv_mul_cancel₀ hc2]
      · simp [Polynomial.eval₂_mul, Polynomial.eval₂_C,
              show Polynomial.eval₂ (algebraMap F E) a q = 0 from hq_eval]
    -- We'll construct the monic quadratic directly.
    have h_div : minpoly F a ∣ q := minpoly.dvd F a hq_eval
    have h_deg_le : (minpoly F a).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_le_of_dvd h_div hq_ne) hq_deg
    let K : IntermediateField F E := IntermediateField.adjoin F {a}
    have hK_dim : Module.finrank F K = (minpoly F a).natDegree := by
      exact IntermediateField.adjoin.finrank h_int
    have h_dvd_dim : Module.finrank F K ∣ Module.finrank F E := by
      have := Module.finrank_mul_finrank F K E
      exact ⟨Module.finrank K E, this.symm⟩
    rw [hdim, hK_dim] at h_dvd_dim
    have h_pos : 0 < (minpoly F a).natDegree := minpoly.natDegree_pos h_int
    have h_eq1 : (minpoly F a).natDegree = 1 := by
      have : (minpoly F a).natDegree = 1 ∨ (minpoly F a).natDegree = 2 := by omega
      rcases this with h1 | h2
      · exact h1
      · rw [h2] at h_dvd_dim; omega
    have h_eqK : Module.finrank F K = 1 := by rw [hK_dim, h_eq1]
    have h_mem_bot : a ∈ (⊥ : IntermediateField F E) := by
      have hK_bot : K = ⊥ := IntermediateField.finrank_eq_one_iff.mp h_eqK
      rw [← hK_bot]
      exact IntermediateField.mem_adjoin_simple_self F a
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp h_mem_bot
    exact ha ⟨x, hx⟩

end SingerProof

/--
The Singer construction gives perfect difference sets for `n = p^2 + p + 1` where `p` is a
prime power.
-/
theorem erdos_707.variants.singer_construction (p : ℕ) (hp : IsPrimePow p) :
    ∃ (B : Set ℕ), IsPerfectDifferenceSet B (p^2 + p + 1) ∧ B.ncard = p + 1 := by
  classical
  rw [isPrimePow_nat_iff] at hp
  obtain ⟨r, k, hr, hk, rfl⟩ := hp
  have : Fact r.Prime := ⟨hr⟩
  set q := r ^ k with hq_def
  set m := q ^ 2 + q + 1 with hm_def
  have hq_ge2 : 2 ≤ q := le_trans hr.two_le (Nat.le_self_pow hk.ne' r)
  have hm_pos : 0 < m := by omega
  have hq1_pos : 0 < q - 1 := by omega
  let F := GaloisField r k
  let E := GaloisField r (3 * k)
  obtain ⟨φ⟩ := exists_cubic_field_ext r k hk
  let : Algebra F E := φ.toAlgebra
  have : Fintype F := Fintype.ofFinite F
  have : Fintype E := Fintype.ofFinite E
  have hF_card : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card r k hk.ne']
  have hE_card : Fintype.card E = q ^ 3 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card r (3 * k) (by omega)]
    change r ^ (3 * k) = (r ^ k) ^ 3
    rw [← pow_mul, mul_comm]
  have hdim : Module.finrank F E = 3 := by
    have hc := Module.card_eq_pow_finrank (K := F) (V := E)
    rw [hF_card, hE_card] at hc
    exact Nat.pow_right_injective hq_ge2 hc.symm
  have hEunits_card : Fintype.card Eˣ = m * (q - 1) := by
    rw [Fintype.card_units, hE_card]
    have hq_ge1 : 1 ≤ q := by omega
    have hq3_ge1 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
    zify [hq_ge1, hq3_ge1]
    rw [hm_def]; push_cast; ring
  -- Cyclic generator `g` of `Eˣ`
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hg_ord : orderOf g = m * (q - 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hEunits_card]
  -- Embed `Fˣ` into `Eˣ`
  let ι : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  have hι_inj : Function.Injective ι := by
    intro a b hab
    apply Units.ext
    exact (algebraMap F E).injective (congr_arg Units.val hab)
  have h_mem_range_iff : ∀ u : Eˣ, (∃ c : Fˣ, ι c = u) ↔ u ^ (q - 1) = 1 := by
    intro u
    constructor
    · rintro ⟨c, rfl⟩
      rw [← map_pow]
      have : c ^ (q - 1) = 1 := by
        rw [← hF_card]
        have := pow_card_eq_one (x := c)
        rwa [Fintype.card_units] at this
      rw [this, map_one]
    · intro hu
      -- The polynomial `X^(q-1) - 1` has at most `q-1` roots in `E`, and `ι(Fˣ)` has `q-1` of them.
      let S : Finset Eˣ := Finset.univ.image ι
      let T : Finset Eˣ := Finset.univ.filter (fun x : Eˣ => x ^ (q - 1) = 1)
      have hST : S ⊆ T := by
        intro x hx
        simp only [S, T, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hx ⊢
        obtain ⟨c, rfl⟩ := hx
        rw [← map_pow]
        have : c ^ (q - 1) = 1 := by
          rw [← hF_card]
          have := pow_card_eq_one (x := c)
          rwa [Fintype.card_units] at this
        rw [this, map_one]
      have hS_card : S.card = q - 1 := by
        rw [Finset.card_image_of_injective _ hι_inj, Finset.card_univ, Fintype.card_units, hF_card]
      have hT_card_le : T.card ≤ q - 1 := by
        let T' : Finset E := T.image Units.val
        have hT'_card : T'.card = T.card := Finset.card_image_of_injective _ Units.val_injective
        rw [← hT'_card]
        have hsub : T' ⊆ (X ^ (q - 1) - 1 : Polynomial E).roots.toFinset := by
          intro x hx
          simp only [T', T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Multiset.mem_toFinset] at hx ⊢
          obtain ⟨y, hy, rfl⟩ := hx
          rw [show (1 : Polynomial E) = Polynomial.C (1 : E) by simp,
              Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hq1_pos (1 : E))]
          simp [← Units.val_pow_eq_pow_val, hy]
        calc T'.card ≤ (X ^ (q - 1) - 1 : Polynomial E).roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ (X ^ (q - 1) - 1 : Polynomial E).roots.card := Multiset.toFinset_card_le _
          _ ≤ (X ^ (q - 1) - 1 : Polynomial E).natDegree := Polynomial.card_roots' _
          _ = q - 1 := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
            · exact Polynomial.natDegree_X_pow (q - 1)
            · simp [hq1_pos]
      have hS_eq_T : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
      have huT : u ∈ T := by simp [T, hu]
      rw [← hS_eq_T] at huT
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at huT
      exact huT
  -- Power equivalence: every `u : Eˣ` decomposes uniquely as `g ^ i * ι c` with `i < m, c : Fˣ`.
  have h_decomp_exists : ∀ u : Eˣ, ∃ (i : ℕ) (hi : i < m) (c : Fˣ), u = g ^ i * ι c := by
    intro u
    have hmem : u ∈ Subgroup.zpowers g := hg u
    obtain ⟨t, rfl⟩ := hmem
    let tnat : ℕ := (t % (orderOf g : ℤ)).toNat
    have hord_pos : 0 < orderOf g := by
      rw [hg_ord]; exact Nat.mul_pos hm_pos hq1_pos
    have htnat_eq : (tnat : ℤ) = t % (orderOf g : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg t (Int.natCast_ne_zero.mpr hord_pos.ne'))
    have hpow_eq : g ^ t = g ^ tnat := by
      rw [← zpow_natCast, htnat_eq]
      exact (zpow_mod_orderOf g t).symm
    have htnat_lt : tnat < m * (q - 1) := by
      rw [← hg_ord]
      have hpos_z : (0 : ℤ) < (orderOf g : ℤ) := Int.natCast_pos.mpr hord_pos
      have := Int.emod_lt_of_pos t hpos_z
      have hnn := Int.emod_nonneg t hpos_z.ne'
      exact (Int.toNat_lt hnn).mpr this
    let i := tnat % m
    let s := tnat / m
    have hi : i < m := Nat.mod_lt tnat hm_pos
    have h_eq : tnat = i + m * s := (Nat.mod_add_div tnat m).symm
    have hgs_mem : ∃ c : Fˣ, ι c = g ^ (m * s) := by
      rw [h_mem_range_iff]
      rw [← pow_mul]
      have : m * s * (q - 1) = orderOf g * s := by rw [hg_ord]; ring
      rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
    obtain ⟨c, hc⟩ := hgs_mem
    refine ⟨i, hi, c, ?_⟩
    dsimp only
    rw [hpow_eq, h_eq, pow_add, hc]
  have h_pow_mod_mem_F : ∀ i j : ℕ, (∃ c : Fˣ, g ^ i * ι c = g ^ j) ↔ i % m = j % m := by
    intro i j
    constructor
    · rintro ⟨c, hc⟩
      have hpow : (g ^ i) ^ (q - 1) = (g ^ j) ^ (q - 1) := by
        rw [← hc, mul_pow]
        have hc1 : (ι c) ^ (q - 1) = 1 := (h_mem_range_iff (ι c)).mp ⟨c, rfl⟩
        rw [hc1, mul_one]
      rw [← pow_mul, ← pow_mul] at hpow
      have hmod : i * (q - 1) ≡ j * (q - 1) [MOD orderOf g] := by
        rwa [pow_eq_pow_iff_modEq] at hpow
      rw [hg_ord] at hmod
      have : i * (q - 1) % (m * (q - 1)) = j * (q - 1) % (m * (q - 1)) := hmod
      rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at this
      exact Nat.eq_of_mul_eq_mul_right hq1_pos this
    · intro hmod
      have hpow : (g ^ i) ^ (q - 1) = (g ^ j) ^ (q - 1) := by
        rw [← pow_mul, ← pow_mul, pow_eq_pow_iff_modEq, hg_ord]
        change i * (q - 1) % (m * (q - 1)) = j * (q - 1) % (m * (q - 1))
        rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, hmod]
      have hdiv_pow : (g ^ j * (g ^ i)⁻¹) ^ (q - 1) = 1 := by
        rw [mul_pow, inv_pow, hpow, mul_inv_cancel]
      obtain ⟨c, hc⟩ := (h_mem_range_iff _).mpr hdiv_pow
      refine ⟨c, ?_⟩
      calc g ^ i * ι c = g ^ i * (g ^ j * (g ^ i)⁻¹) := by rw [hc]
        _ = g ^ j := by group
  have h_not_in_F : ∀ d : ℕ, 0 < d → d < m → ((g ^ d : Eˣ) : E) ∉ Set.range (algebraMap F E) := by
    intro d hd_pos hd_lt ⟨x, hx⟩
    have hx_ne : x ≠ 0 := by
      intro h0; rw [h0, map_zero] at hx
      exact (g ^ d).ne_zero hx.symm
    let c : Fˣ := Units.mk0 x hx_ne
    have hιc : ι c = g ^ d := Units.ext hx
    have h1 : g ^ 0 * ι c = g ^ d := by simpa using hιc
    have hmod := (h_pow_mod_mem_F 0 d).mp ⟨c, h1⟩
    rw [Nat.zero_mod, Nat.mod_eq_of_lt hd_lt] at hmod
    omega
  -- Choose a nonzero `F`-linear functional `ψ : E →ₗ[F] F`.
  let b := Module.finBasis F E
  let ψ : E →ₗ[F] F := b.coord ⟨0, by omega⟩
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have := congr_arg (fun f => f (b ⟨0, by omega⟩)) h0
    simp [ψ] at this
  have hker_dim : Module.finrank F (LinearMap.ker ψ) = 2 := by
    have h_rn := LinearMap.finrank_range_add_finrank_ker ψ
    have hrange_pos : 0 < Module.finrank F (LinearMap.range ψ) := by
      have hne : ∃ v, ψ v ≠ 0 := by
        by_contra h; push Not at h; exact hψ_ne (LinearMap.ext h)
      obtain ⟨v, hv⟩ := hne
      refine Module.finrank_pos_iff.mpr ?_
      exact ⟨⟨ψ v, v, rfl⟩, 0, fun h => hv (congr_arg Subtype.val h)⟩
    have hrange_le : Module.finrank F (LinearMap.range ψ) ≤ 1 := by
      calc Module.finrank F (LinearMap.range ψ) ≤ Module.finrank F F :=
            Submodule.finrank_le _
        _ = 1 := Module.finrank_self F
    have hrange_eq : Module.finrank F (LinearMap.range ψ) = 1 := by omega
    rw [hdim, hrange_eq] at h_rn
    omega
  -- Define the Singer difference set `B ⊆ {0, ..., m-1}`.
  let Bfin : Finset ℕ := (Finset.range m).filter (fun i => ψ ((g ^ i : Eˣ) : E) = 0)
  let B : Set ℕ := (Bfin : Set ℕ)
  -- Helper: cardinality of a 1D or 2D subspace's intersection with `{ g^i | i < m }`
  have h_sub_count : ∀ (S : Submodule F E) (hS : 0 < Module.finrank F S),
      ((Finset.range m).filter (fun i => ((g ^ i : Eˣ) : E) ∈ S)).card * (q - 1) =
      q ^ (Module.finrank F S) - 1 := by
    intro S _
    let I := (Finset.range m).filter (fun i => ((g ^ i : Eˣ) : E) ∈ S)
    let U : Finset (I × Fˣ) := Finset.univ
    let f : I × Fˣ → E := fun ⟨⟨i, _⟩, c⟩ => ((g ^ i * ι c : Eˣ) : E)
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨i₁, hi₁⟩, c₁⟩ ⟨⟨i₂, hi₂⟩, c₂⟩ heq
      have hu : g ^ i₁ * ι c₁ = g ^ i₂ * ι c₂ := Units.ext heq
      have hi1_lt : i₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
      have hi2_lt : i₂ < m := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
      have hmod : i₁ % m = i₂ % m := by
        refine (h_pow_mod_mem_F i₁ i₂).mp ⟨c₁ * c₂⁻¹, ?_⟩
        rw [map_mul, map_inv, ← mul_assoc, hu, mul_inv_cancel_right]
      rw [Nat.mod_eq_of_lt hi1_lt, Nat.mod_eq_of_lt hi2_lt] at hmod
      subst hmod
      have hc : ι c₁ = ι c₂ := mul_left_cancel hu
      have hc' : c₁ = c₂ := hι_inj hc
      subst hc'
      rfl
    let T : Finset E := Finset.univ.filter (fun x : E => x ∈ S ∧ x ≠ 0)
    have h_img : U.image f = T := by
      ext x
      simp only [U, T, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Prod.exists]
      constructor
      · rintro ⟨⟨i, hi⟩, c, rfl⟩
        have hmemS : ((g ^ i : Eˣ) : E) ∈ S := (Finset.mem_filter.mp hi).2
        refine ⟨?_, (g ^ i * ι c).ne_zero⟩
        change ((g ^ i * ι c : Eˣ) : E) ∈ S
        have : ((g ^ i * ι c : Eˣ) : E) = (c : F) • ((g ^ i : Eˣ) : E) := by
          simp [ι, Algebra.smul_def, mul_comm]
        rw [this]
        exact S.smul_mem (c : F) hmemS
      · rintro ⟨hxS, hx0⟩
        let u : Eˣ := Units.mk0 x hx0
        obtain ⟨i, hi_lt, c, huc⟩ := h_decomp_exists u
        have hmemS : ((g ^ i : Eˣ) : E) ∈ S := by
          have : ((g ^ i : Eˣ) : E) = ((c⁻¹ : Fˣ) : F) • x := by
            have hx_eq : x = (c : F) • ((g ^ i : Eˣ) : E) := by
              have := congr_arg Units.val huc
              simpa [u, ι, Algebra.smul_def, mul_comm] using this
            rw [hx_eq, smul_smul]
            simp
          rw [this]
          exact S.smul_mem _ hxS
        exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, hmemS⟩⟩, c,
          by simpa [u, f] using congr_arg Units.val huc.symm⟩
    have hT_card : T.card = q ^ (Module.finrank F S) - 1 := by
      have hScard : Fintype.card S = q ^ (Module.finrank F S) := by
        rw [Module.card_eq_pow_finrank (K := F) (V := S), hF_card]
      have hT_eq : T.card = (Finset.univ.filter (fun x : S => x ≠ 0)).card := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.1⟩) ?_ ?_ ?_
        · intro x hx
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro h0; exact hx.2 (congr_arg Subtype.val h0)
        · intro a _ b _ h; exact congr_arg Subtype.val h
        · intro ⟨x, hxS⟩ hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, fun h0 => hx (Subtype.ext h0)⟩, rfl⟩
      rw [hT_eq]
      have : (Finset.univ.filter (fun x : S => x ≠ 0)) = Finset.univ.erase (0 : S) := by
        ext x; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hScard]
    have hU_card : (U.image f).card = I.card * (q - 1) := by
      rw [Finset.card_image_of_injective _ hf_inj]
      change (Finset.univ : Finset (I × Fˣ)).card = I.card * (q - 1)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_units, hF_card]
    rw [← hU_card, h_img, hT_card]
  -- Prove `B.ncard = q + 1`.
  have hB_card : B.ncard = q + 1 := by
    have hB_eq : B.ncard = Bfin.card := Set.ncard_coe_finset Bfin
    rw [hB_eq]
    have hcnt := h_sub_count (LinearMap.ker ψ) (by omega)
    rw [hker_dim] at hcnt
    have hBfin_eq : Bfin = (Finset.range m).filter (fun i => ((g ^ i : Eˣ) : E) ∈ LinearMap.ker ψ) := by
      ext i; simp [Bfin]
    rw [← hBfin_eq] at hcnt
    have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
      ring
    rw [hsq] at hcnt
    exact Nat.eq_of_mul_eq_mul_right hq1_pos hcnt
  -- Key intersection lemma: for `0 < d < m`, there is a unique `j < m` with `j ∈ B` and `(j + d) % m ∈ B`.
  have h_unique_pair : ∀ d : ℕ, 0 < d → d < m →
      ∃! j : ℕ, j ∈ B ∧ (j + d) % m ∈ B := by
    intro d hd_pos hd_lt
    let H := LinearMap.ker ψ
    let ψd : E →ₗ[F] F := ψ.comp (LinearMap.mulLeft F ((g ^ d : Eˣ) : E))
    let H' := LinearMap.ker ψd
    have hψd_ne : ψd ≠ 0 := by
      intro h0
      apply hψ_ne
      ext x
      have := congr_arg (fun f => f (((g ^ d)⁻¹ : Eˣ) * x)) h0
      simpa [ψd, mul_assoc] using this
    have hH'_dim : Module.finrank F H' = 2 := by
      have h_rn := LinearMap.finrank_range_add_finrank_ker ψd
      have hrange_pos : 0 < Module.finrank F (LinearMap.range ψd) := by
        have hne : ∃ v, ψd v ≠ 0 := by
          by_contra h; push Not at h; exact hψd_ne (LinearMap.ext h)
        obtain ⟨v, hv⟩ := hne
        refine Module.finrank_pos_iff.mpr ?_
        exact ⟨⟨ψd v, v, rfl⟩, 0, fun h => hv (congr_arg Subtype.val h)⟩
      have hrange_le : Module.finrank F (LinearMap.range ψd) ≤ 1 := by
        calc Module.finrank F (LinearMap.range ψd) ≤ Module.finrank F F :=
              Submodule.finrank_le _
          _ = 1 := Module.finrank_self F
      have hrange_eq : Module.finrank F (LinearMap.range ψd) = 1 := by omega
      rw [hdim, hrange_eq] at h_rn
      exact Nat.add_left_cancel (h_rn.trans rfl)
    have hH_ne : H ≠ H' := by
      intro heq
      -- If `H = H'`, then `H` is invariant under multiplication by `a = g^d`.
      let a : E := ((g ^ d : Eˣ) : E)
      have ha_not : a ∉ Set.range (algebraMap F E) := h_not_in_F d hd_pos hd_lt
      have h_inv : ∀ v ∈ H, a * v ∈ H := by
        intro v hv
        rw [heq] at hv
        exact hv
      have hH_ne_bot : H ≠ ⊥ := by
        intro hbot
        have : Module.finrank F H = 0 := by rw [hbot, finrank_bot]
        exact absurd this (by change Module.finrank F (LinearMap.ker ψ) ≠ 0; omega)
      obtain ⟨v, hvH, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH_ne_bot
      have hv1 : a * v ∈ H := h_inv v hvH
      have hv2 : a ^ 2 * v ∈ H := by
        have := h_inv (a * v) hv1
        rwa [← mul_assoc, ← sq] at this
      have hli := linIndep_one_a_a_sq hdim a ha_not
      let f : Fin 3 → H := ![⟨v, hvH⟩, ⟨a * v, hv1⟩, ⟨a ^ 2 * v, hv2⟩]
      have hli_H : LinearIndependent F f := by
        rw [Fintype.linearIndependent_iff] at hli ⊢
        intro c hc
        apply hli c
        have hcE : c 0 • v + c 1 • (a * v) + c 2 • (a ^ 2 * v) = 0 := by
          have := congr_arg Subtype.val hc
          simpa [f, Fin.sum_univ_three] using this
        have hfactor : (c 0 • (1 : E) + c 1 • a + c 2 • (a ^ 2)) * v = 0 := by
          simp only [Algebra.smul_def, mul_one] at hcE ⊢
          linear_combination hcE
        have hz : c 0 • (1 : E) + c 1 • a + c 2 • (a ^ 2) = 0 :=
          (mul_eq_zero.mp hfactor).resolve_right hv0
        simpa [Fin.sum_univ_three] using hz
      have hle := hli_H.fintype_card_le_finrank
      simp only [Fintype.card_fin] at hle
      change 3 ≤ Module.finrank F (LinearMap.ker ψ) at hle
      omega
    have hsup_dim : Module.finrank F (H ⊔ H' : Submodule F E) = 3 := by
      have hle : Module.finrank F (H ⊔ H' : Submodule F E) ≤ 3 := by
        calc Module.finrank F (H ⊔ H' : Submodule F E) ≤ Module.finrank F E :=
              Submodule.finrank_le _
          _ = 3 := hdim
      have hlt : Module.finrank F H < Module.finrank F (H ⊔ H' : Submodule F E) := by
        refine Submodule.finrank_lt_finrank_of_lt ?_
        refine lt_of_le_of_ne le_sup_left ?_
        intro h_eq
        have hle' : H' ≤ H := by rw [h_eq]; exact le_sup_right
        have heq_sub : H' = H := Submodule.eq_of_le_of_finrank_eq hle' (by rw [hH'_dim, hker_dim])
        exact hH_ne heq_sub.symm
      change Module.finrank F (LinearMap.ker ψ) < Module.finrank F (H ⊔ H' : Submodule F E) at hlt
      omega
    have hinf_dim : Module.finrank F (H ⊓ H' : Submodule F E) = 1 := by
      have h_gr := Submodule.finrank_sup_add_finrank_inf_eq H H'
      rw [hker_dim, hH'_dim, hsup_dim] at h_gr
      omega
    have hcnt := h_sub_count (H ⊓ H') (by omega)
    rw [hinf_dim, pow_one] at hcnt
    have hcard_one : ((Finset.range m).filter (fun j => ((g ^ j : Eˣ) : E) ∈ H ⊓ H')).card = 1 := by
      have : 1 * (q - 1) = q - 1 := one_mul _
      exact Nat.eq_of_mul_eq_mul_right hq1_pos (by rwa [this])
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard_one
    have h_mem_iff : ∀ x : ℕ, (x ∈ B ∧ (x + d) % m ∈ B) ↔
        x ∈ (Finset.range m).filter (fun j => ((g ^ j : Eˣ) : E) ∈ H ⊓ H') := by
      intro x
      simp only [B, Bfin, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
        Submodule.mem_inf, H, H', LinearMap.mem_ker, ψd, LinearMap.comp_apply,
        LinearMap.mulLeft_apply]
      constructor
      · rintro ⟨⟨hx_lt, hψx⟩, ⟨_, hψxd⟩⟩
        refine ⟨hx_lt, hψx, ?_⟩
        -- `g^((x + d) % m)` and `g^d * g^x` differ by an element of `Fˣ`.
        have hmod : (x + d) % m = (x + d) % m := rfl
        obtain ⟨c, hc⟩ := (h_pow_mod_mem_F (x + d) ((x + d) % m)).mpr (by rw [Nat.mod_mod])
        have heq_val : ((g ^ ((x + d) % m) : Eˣ) : E) = (c : F) • (((g ^ d : Eˣ) : E) * ((g ^ x : Eˣ) : E)) := by
          have := congr_arg Units.val hc
          rw [pow_add, mul_comm (g ^ x) (g ^ d)] at this
          simpa [ι, Algebra.smul_def, mul_comm] using this.symm
        rw [heq_val, map_smul] at hψxd
        exact (smul_eq_zero.mp hψxd).resolve_left c.ne_zero
      · rintro ⟨hx_lt, hψx, hψxd⟩
        refine ⟨⟨hx_lt, hψx⟩, ⟨Nat.mod_lt _ hm_pos, ?_⟩⟩
        obtain ⟨c, hc⟩ := (h_pow_mod_mem_F (x + d) ((x + d) % m)).mpr (by rw [Nat.mod_mod])
        have heq_val : ((g ^ ((x + d) % m) : Eˣ) : E) = (c : F) • (((g ^ d : Eˣ) : E) * ((g ^ x : Eˣ) : E)) := by
          have := congr_arg Units.val hc
          rw [pow_add, mul_comm (g ^ x) (g ^ d)] at this
          simpa [ι, Algebra.smul_def, mul_comm] using this.symm
        rw [heq_val, map_smul, hψxd, smul_zero]
    refine ⟨j, (h_mem_iff j).mpr (by rw [hj]; simp), fun y hy => ?_⟩
    have hy' := (h_mem_iff y).mp hy
    rw [hj, Finset.mem_singleton] at hy'
    exact hy'
  -- Assemble `IsPerfectDifferenceSet B m`.
  refine ⟨B, ?_, hB_card⟩
  refine ⟨?mapsTo, ?injOn, ?surjOn⟩
  · rintro ⟨a, b⟩ hab
    simp only [Set.mem_offDiag] at hab
    obtain ⟨ha, hb, hne⟩ := hab
    have ha_lt : a < m := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb_lt : b < m := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    simp only [Set.mem_ofPred_eq, ne_eq, sub_eq_zero]
    intro heq
    have := (ZMod.natCast_eq_natCast_iff' a b m).mp heq
    rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at this
    exact hne this
  · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Set.mem_offDiag] at h1 h2
    obtain ⟨ha1, hb1, hne1⟩ := h1
    obtain ⟨ha2, hb2, hne2⟩ := h2
    have ha1_lt : a₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp ha1).1
    have hb1_lt : b₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp hb1).1
    have ha2_lt : a₂ < m := Finset.mem_range.mp (Finset.mem_filter.mp ha2).1
    have hb2_lt : b₂ < m := Finset.mem_range.mp (Finset.mem_filter.mp hb2).1
    have hz_ne : ((a₁ : ZMod m) - (b₁ : ZMod m)) ≠ 0 := by
      intro h0
      have := (ZMod.natCast_eq_natCast_iff' a₁ b₁ m).mp (sub_eq_zero.mp h0)
      rw [Nat.mod_eq_of_lt ha1_lt, Nat.mod_eq_of_lt hb1_lt] at this
      exact hne1 this
    let d : ℕ := ((a₁ : ZMod m) - (b₁ : ZMod m)).val
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => hz_ne ((ZMod.val_eq_zero _).mp h0))
    have hd_lt : d < m := by
      have : NeZero m := ⟨hm_pos.ne'⟩
      exact ZMod.val_lt _
    have h_a1 : (b₁ + d) % m = a₁ := by
      have : NeZero m := ⟨hm_pos.ne'⟩
      have hz : (((b₁ + d) % m : ℕ) : ZMod m) = (a₁ : ZMod m) := by
        simp [d, ZMod.natCast_mod]
      have := (ZMod.natCast_eq_natCast_iff' ((b₁ + d) % m) a₁ m).mp hz
      rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hm_pos), Nat.mod_eq_of_lt ha1_lt] at this
    have h_a2 : (b₂ + d) % m = a₂ := by
      have : NeZero m := ⟨hm_pos.ne'⟩
      have hz : (((b₂ + d) % m : ℕ) : ZMod m) = (a₂ : ZMod m) := by
        simp [d, heq, ZMod.natCast_mod]
      have := (ZMod.natCast_eq_natCast_iff' ((b₂ + d) % m) a₂ m).mp hz
      rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hm_pos), Nat.mod_eq_of_lt ha2_lt] at this
    obtain ⟨j, _, hj_uniq⟩ := h_unique_pair d hd_pos hd_lt
    have hb1_eq : b₁ = j := hj_uniq b₁ ⟨hb1, by rwa [h_a1]⟩
    have hb2_eq : b₂ = j := hj_uniq b₂ ⟨hb2, by rwa [h_a2]⟩
    have hb_eq : b₁ = b₂ := by rw [hb1_eq, hb2_eq]
    have ha_eq : a₁ = a₂ := by rw [← h_a1, ← h_a2, hb_eq]
    exact Prod.ext ha_eq hb_eq
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    have : NeZero m := ⟨hm_pos.ne'⟩
    let d : ℕ := x.val
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).mp h0))
    have hd_lt : d < m := ZMod.val_lt x
    obtain ⟨j, ⟨hjB, hjdB⟩, _⟩ := h_unique_pair d hd_pos hd_lt
    let i := (j + d) % m
    have hij_ne : i ≠ j := by
      intro heq
      have hz : (i : ZMod m) - (j : ZMod m) = 0 := by rw [heq, sub_self]
      have hz' : (i : ZMod m) - (j : ZMod m) = x := by
        simp [i, d, ZMod.natCast_mod]
      exact hx (hz'.symm.trans hz)
    refine ⟨(i, j), ⟨hjdB, hjB, hij_ne⟩, ?_⟩
    simp [i, d, ZMod.natCast_mod]

end Erdos707
