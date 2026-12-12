import Target

private def CaminaOdd.multiplier (j : ZMod 21) : ZMod 301 :=
  9 ^ j.val

private theorem CaminaOdd.mul_add (j k : ZMod 21) :
    CaminaOdd.multiplier (j + k) = CaminaOdd.multiplier j * CaminaOdd.multiplier k := by
  have horder : (9 : ZMod 301) ^ (21 : ℕ) = 1 := by decide
  unfold CaminaOdd.multiplier
  rw [ZMod.val_add, ← pow_add]
  conv_rhs =>
    rw [← Nat.mod_add_div (j.val + k.val) 21, pow_add, pow_mul, horder, one_pow, mul_one]

private structure CaminaOdd.Element where
  translation : ZMod 301
  exponent : ZMod 21
  deriving DecidableEq

private instance : One CaminaOdd.Element :=
  ⟨⟨0, 0⟩⟩

private instance : Mul CaminaOdd.Element :=
  ⟨fun x y => ⟨x.translation + CaminaOdd.multiplier x.exponent * y.translation,
    x.exponent + y.exponent⟩⟩

private instance : Inv CaminaOdd.Element :=
  ⟨fun x => ⟨-(CaminaOdd.multiplier (-x.exponent) * x.translation), -x.exponent⟩⟩

private theorem CaminaOdd.ext {x y : CaminaOdd.Element}
    (ha : x.translation = y.translation) (hb : x.exponent = y.exponent) : x = y := by
  cases x
  cases y
  simp_all

private instance : Group CaminaOdd.Element :=
  Group.ofLeftAxioms
    (fun x y z => by
      apply CaminaOdd.ext
      · change (x.translation + CaminaOdd.multiplier x.exponent * y.translation) +
          CaminaOdd.multiplier (x.exponent + y.exponent) * z.translation =
          x.translation + CaminaOdd.multiplier x.exponent *
            (y.translation + CaminaOdd.multiplier y.exponent * z.translation)
        rw [CaminaOdd.mul_add]
        ring
      · exact add_assoc _ _ _)
    (fun x => by
      apply CaminaOdd.ext
      · change 0 + CaminaOdd.multiplier 0 * x.translation = x.translation
        have : CaminaOdd.multiplier 0 = 1 := by decide
        rw [this, one_mul, zero_add]
      · exact zero_add _)
    (fun x => by
      apply CaminaOdd.ext
      · exact neg_add_cancel _
      · exact neg_add_cancel _)

private def CaminaOdd.coord : CaminaOdd.Element ≃ ZMod 301 × ZMod 21 where
  toFun x := (x.translation, x.exponent)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Finite CaminaOdd.Element :=
  Finite.of_injective CaminaOdd.coord CaminaOdd.coord.injective

private theorem CaminaOdd.card : Nat.card CaminaOdd.Element = 6321 := by
  rw [Nat.card_congr CaminaOdd.coord, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private def CaminaOdd.shift (a : ZMod 301) : CaminaOdd.Element := ⟨a, 0⟩
private def CaminaOdd.rotate (b : ZMod 21) : CaminaOdd.Element := ⟨0, b⟩

private theorem CaminaOdd.center : Subgroup.center CaminaOdd.Element = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [Subgroup.mem_bot]
  have hcomm := Subgroup.mem_center_iff.mp hx
  have hshift := congrArg CaminaOdd.Element.translation (hcomm (CaminaOdd.shift 1))
  change 1 + CaminaOdd.multiplier 0 * x.translation =
    x.translation + CaminaOdd.multiplier x.exponent * 1 at hshift
  have hzero : CaminaOdd.multiplier 0 = 1 := by decide
  have hexp : x.exponent = 0 := by
    apply (show ∀ j : ZMod 21, CaminaOdd.multiplier j = 1 → j = 0 by decide)
    rw [hzero, one_mul, mul_one, add_comm 1] at hshift
    exact (add_left_cancel hshift).symm
  have hrot := congrArg CaminaOdd.Element.translation (hcomm (CaminaOdd.rotate 1))
  change 0 + CaminaOdd.multiplier 1 * x.translation =
    x.translation + CaminaOdd.multiplier x.exponent * 0 at hrot
  have hone : CaminaOdd.multiplier 1 = 9 := by decide
  simp only [hone, zero_add, mul_zero, add_zero] at hrot
  have h8 : (8 : ZMod 301) * x.translation = 0 := by
    linear_combination hrot
  have hInv : (113 : ZMod 301) * 8 = 1 := by decide
  apply CaminaOdd.ext _ hexp
  change x.translation = 0
  calc
    x.translation = ((113 : ZMod 301) * 8) * x.translation := by rw [hInv, one_mul]
    _ = 0 := by rw [mul_assoc, h8, mul_zero]

private theorem CaminaOdd.rotate_commute (b c : ZMod 21) :
    Commute (CaminaOdd.rotate b) (CaminaOdd.rotate c) := by
  apply CaminaOdd.ext
  · change 0 + CaminaOdd.multiplier b * 0 = 0 + CaminaOdd.multiplier c * 0
    simp
  · exact add_comm _ _

private theorem CaminaOdd.shift_conj (a : ZMod 301) (b : ZMod 21) :
    MulAut.conj (CaminaOdd.shift a) (CaminaOdd.rotate b) =
      ⟨(1 - CaminaOdd.multiplier b) * a, b⟩ := by
  have hzero : CaminaOdd.multiplier 0 = 1 := by decide
  rw [MulAut.conj_apply]
  apply CaminaOdd.ext
  · change (a + CaminaOdd.multiplier 0 * 0) +
      CaminaOdd.multiplier (0 + b) * (-(CaminaOdd.multiplier (-0) * a)) =
      (1 - CaminaOdd.multiplier b) * a
    simp [hzero]
    ring
  · change 0 + b + -0 = b
    simp

private theorem CaminaOdd.has_order_seven (x : CaminaOdd.Element) :
    ∃ y ∈ Subgroup.centralizer {x}, orderOf y = 7 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases hx : x.exponent.val % 3 = 0
  · refine ⟨CaminaOdd.shift 43, Subgroup.mem_centralizer_singleton_iff.mpr ?_,
      orderOf_eq_prime (by decide) (by decide)⟩
    have hfix : CaminaOdd.multiplier x.exponent * 43 = 43 :=
      (show ∀ j : ZMod 21, j.val % 3 = 0 → CaminaOdd.multiplier j * 43 = 43 by decide)
        x.exponent hx
    have hzero : CaminaOdd.multiplier 0 = 1 := by decide
    apply CaminaOdd.ext
    · change 43 + CaminaOdd.multiplier 0 * x.translation =
        x.translation + CaminaOdd.multiplier x.exponent * 43
      rw [hfix, hzero, one_mul, add_comm]
    · change 0 + x.exponent = x.exponent + 0
      simp
  · let t := 1 - CaminaOdd.multiplier x.exponent
    have ht : Nat.Coprime t.val 301 :=
      (show ∀ j : ZMod 21, j.val % 3 ≠ 0 →
        Nat.Coprime (1 - CaminaOdd.multiplier j).val 301 by decide) x.exponent hx
    let u := ZMod.unitOfCoprime t.val ht
    have hu : (u : ZMod 301) = t := by
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    let a := ((u⁻¹ : (ZMod 301)ˣ) : ZMod 301) * x.translation
    let e := MulAut.conj (CaminaOdd.shift a)
    have he : e (CaminaOdd.rotate x.exponent) = x := by
      change MulAut.conj (CaminaOdd.shift a) (CaminaOdd.rotate x.exponent) = x
      rw [CaminaOdd.shift_conj]
      refine CaminaOdd.ext ?_ ?_
      swap
      · rfl
      change t * a = x.translation
      dsimp [a]
      rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
    refine ⟨e (CaminaOdd.rotate 3), Subgroup.mem_centralizer_singleton_iff.mpr ?_, ?_⟩
    · rw [← he]
      exact (CaminaOdd.rotate_commute 3 x.exponent).map e
    · apply orderOf_eq_prime
      · rw [← map_pow, show CaminaOdd.rotate 3 ^ 7 = 1 by decide, map_one]
      · intro h
        apply (show CaminaOdd.rotate 3 ≠ 1 by decide)
        exact e.injective (h.trans e.map_one.symm)

private theorem CaminaOdd.not_full_index [Fintype CaminaOdd.Element] :
    (Finset.univ.lcm fun x : CaminaOdd.Element => (conjugatesOf x).ncard) ≠
      Nat.card CaminaOdd.Element := by
  classical
  have hclass (x : CaminaOdd.Element) : (conjugatesOf x).ncard ∣ 903 := by
    obtain ⟨y, hy, hord⟩ := CaminaOdd.has_order_seven x
    have hcentralizer := (Subgroup.centralizer {x}).orderOf_dvd_natCard hy
    rw [hord] at hcentralizer
    obtain ⟨q, hq⟩ := hcentralizer
    have hindex := (Subgroup.centralizer {x}).index_mul_card
    rw [Subgroup.index_centralizer_eq_ncard, CaminaOdd.card, hq, ← mul_left_comm] at hindex
    exact ⟨q, by omega⟩
  have hlcm : (Finset.univ.lcm fun x : CaminaOdd.Element => (conjugatesOf x).ncard) ∣ 903 :=
    Finset.lcm_dvd (fun x _ => hclass x)
  intro heq
  rw [heq, CaminaOdd.card] at hlcm
  exact (by decide : ¬ (6321 : ℕ) ∣ 903) hlcm

private def CaminaOdd.translationModSeven : ZMod 301 →+* ZMod 7 :=
  ZMod.castHom (by decide : 7 ∣ 301) _

private def CaminaOdd.exponentModThree : ZMod 21 →+* ZMod 3 :=
  ZMod.castHom (by decide : 3 ∣ 21) _

private abbrev CaminaOdd.G := CaminaOdd.Element

private def CaminaOdd.translations : Subgroup CaminaOdd.G where
  carrier := {x | x.exponent = 0}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change x.exponent + y.exponent = 0
    change x.exponent = 0 at hx
    change y.exponent = 0 at hy
    simp [hx, hy]
  inv_mem' {x} hx := by
    change -x.exponent = 0
    change x.exponent = 0 at hx
    simp [hx]

private theorem CaminaOdd.translations_normal : CaminaOdd.translations.Normal := by
  constructor
  intro x hx g
  change x.exponent = 0 at hx
  change g.exponent + x.exponent + -g.exponent = 0
  simp [hx]

private def CaminaOdd.smallTranslations : Subgroup CaminaOdd.G where
  carrier := {x | x.exponent = 0 ∧ translationModSeven x.translation = 0}
  one_mem' := ⟨rfl, map_zero _⟩
  mul_mem' {x y} hx hy := by
    change x.exponent = 0 ∧ translationModSeven x.translation = 0 at hx
    change y.exponent = 0 ∧ translationModSeven y.translation = 0 at hy
    change x.exponent + y.exponent = 0 ∧
      translationModSeven (x.translation + multiplier x.exponent * y.translation) = 0
    simp [hx.1, hx.2, hy.1, hy.2]
  inv_mem' {x} hx := by
    change x.exponent = 0 ∧ translationModSeven x.translation = 0 at hx
    change -x.exponent = 0 ∧ translationModSeven (-(multiplier (-x.exponent) * x.translation)) = 0
    simp [hx.1, hx.2]

private theorem CaminaOdd.smallTranslations_normal : CaminaOdd.smallTranslations.Normal := by
  constructor
  intro x hx g
  change x.exponent = 0 ∧ translationModSeven x.translation = 0 at hx
  change g.exponent + x.exponent + -g.exponent = 0 ∧
    translationModSeven ((g.translation + multiplier g.exponent * x.translation) +
      multiplier (g.exponent + x.exponent) * (-(multiplier (-g.exponent) * g.translation))) = 0
  have hm : multiplier g.exponent * multiplier (-g.exponent) = 1 := by
    rw [← mul_add, add_neg_cancel]
    decide
  constructor
  · simp [hx.1]
  · rw [hx.1, add_zero, mul_neg, ← mul_assoc, hm, one_mul]
    simp [hx.2]

private def CaminaOdd.sevenExponents : Subgroup CaminaOdd.G where
  carrier := {x | exponentModThree x.exponent = 0}
  one_mem' := map_zero _
  mul_mem' {x y} hx hy := by
    change exponentModThree x.exponent = 0 at hx
    change exponentModThree y.exponent = 0 at hy
    change exponentModThree (x.exponent + y.exponent) = 0
    simp [hx, hy]
  inv_mem' {x} hx := by
    change exponentModThree x.exponent = 0 at hx
    change exponentModThree (-x.exponent) = 0
    simp [hx]

private theorem CaminaOdd.sevenExponents_normal : CaminaOdd.sevenExponents.Normal := by
  constructor
  intro x hx g
  change exponentModThree x.exponent = 0 at hx
  change exponentModThree (g.exponent + x.exponent + -g.exponent) = 0
  simp [hx]

private theorem CaminaOdd.card_translations : Nat.card CaminaOdd.translations = 301 := by
  let e : CaminaOdd.translations ≃ ZMod 301 :=
    { toFun := fun x => x.val.translation
      invFun := fun a => ⟨⟨a, 0⟩, rfl⟩
      left_inv := fun x => Subtype.ext (CaminaOdd.ext rfl x.property.symm)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

private theorem CaminaOdd.card_smallTranslations : Nat.card CaminaOdd.smallTranslations = 43 := by
  let e : CaminaOdd.smallTranslations ≃ {a : ZMod 301 // translationModSeven a = 0} :=
    { toFun := fun x => ⟨x.val.translation, x.property.2⟩
      invFun := fun a => ⟨⟨a, 0⟩, rfl, a.property⟩
      left_inv := fun x => Subtype.ext (CaminaOdd.ext rfl x.property.1.symm)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

private theorem CaminaOdd.card_sevenExponents : Nat.card CaminaOdd.sevenExponents = 2107 := by
  let e : CaminaOdd.sevenExponents ≃ ZMod 301 × {b : ZMod 21 // exponentModThree b = 0} :=
    { toFun := fun x => (x.val.translation, ⟨x.val.exponent, x.property⟩)
      invFun := fun ab => ⟨⟨ab.1, ab.2.val⟩, ab.2.property⟩
      left_inv := fun x => Subtype.ext (CaminaOdd.ext rfl rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]
  rw [Nat.card_eq_fintype_card]
  decide

private def CaminaOdd.normalSeries : ℕ → Subgroup CaminaOdd.G
  | 0 => ⊥
  | 1 => CaminaOdd.smallTranslations
  | 2 => CaminaOdd.translations
  | 3 => CaminaOdd.sevenExponents
  | _ + 4 => ⊤

private theorem CaminaOdd.series_normal (i : ℕ) : (CaminaOdd.normalSeries i).Normal := by
  match i with
  | 0 => exact Subgroup.normal_bot
  | 1 => exact CaminaOdd.smallTranslations_normal
  | 2 => exact CaminaOdd.translations_normal
  | 3 => exact CaminaOdd.sevenExponents_normal
  | _ + 4 => exact Subgroup.normal_top

private theorem CaminaOdd.series_step (i : ℕ) (hi : i < 4) :
    CaminaOdd.normalSeries i ≤ CaminaOdd.normalSeries (i + 1) ∧
      ∃ p : ℕ, Nat.Prime p ∧
        Nat.card (CaminaOdd.normalSeries (i + 1)) = p * Nat.card (CaminaOdd.normalSeries i) := by
  match i with
  | 0 =>
    refine ⟨bot_le, 43, by decide, ?_⟩
    change Nat.card CaminaOdd.smallTranslations = 43 * Nat.card (⊥ : Subgroup CaminaOdd.G)
    rw [CaminaOdd.card_smallTranslations, Subgroup.card_bot, mul_one]
  | 1 =>
    refine ⟨fun x hx => hx.1, 7, by decide, ?_⟩
    change Nat.card CaminaOdd.translations = 7 * Nat.card CaminaOdd.smallTranslations
    rw [CaminaOdd.card_translations, CaminaOdd.card_smallTranslations]
  | 2 =>
    refine ⟨?_, 7, by decide, ?_⟩
    · intro x hx
      change x.exponent = 0 at hx
      change CaminaOdd.exponentModThree x.exponent = 0
      simp [hx]
    · change Nat.card CaminaOdd.sevenExponents = 7 * Nat.card CaminaOdd.translations
      rw [CaminaOdd.card_sevenExponents, CaminaOdd.card_translations]
  | 3 =>
    refine ⟨le_top, 3, by decide, ?_⟩
    change Nat.card (⊤ : Subgroup CaminaOdd.G) = 3 * Nat.card CaminaOdd.sevenExponents
    rw [Subgroup.card_top, CaminaOdd.card, CaminaOdd.card_sevenExponents]
  | j + 4 => omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let _ : Fintype CaminaOdd.G := Fintype.ofFinite _
  have hs : ∃ (n : ℕ) (H : ℕ → Subgroup CaminaOdd.G),
      H 0 = ⊥ ∧ H n = ⊤ ∧ (∀ i : ℕ, i ≤ n → (H i).Normal) ∧
        (∀ i : ℕ, i < n → H i ≤ H (i + 1) ∧
          ∃ p : ℕ, Nat.Prime p ∧ Nat.card (H (i + 1)) = p * Nat.card (H i)) :=
    ⟨4, CaminaOdd.normalSeries, rfl, rfl, fun i _ => CaminaOdd.series_normal i,
      CaminaOdd.series_step⟩
  exact CaminaOdd.not_full_index (h CaminaOdd.G hs CaminaOdd.center)
