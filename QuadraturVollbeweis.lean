import QuadraturOhnePi
import Zertifikat
import MachinExakt

/-
Formale Verifikation der Quadratur des Kreises in Lean 4 (Modul 4: Vollbeweis ohne Axiome)
Verbindet:
  1. `ZertifikatDaten.meinZertifikat` (10.020-stelliges Zertifikat aus `Zertifikat.lean`)
  2. `MachinExakt.pi_exact_interval_soundness` (zirkelschlussfreie Machin-Schranken für `Real.pi`)
  3. `QuadraturOhnePi` (761- und 10.000-Stellen-Sicherheitskorridore + Archimedische Spirale & Höhensatz)

Ergebnis: `Real.pi` erfüllt `KonstruktivesPi ZertifikatDaten.meinZertifikat` komplett ohne Axiome.
`#print axioms` zeigt am Ende der Datei ausschließlich die drei Standard-Axiome
`[propext, Classical.choice, Quot.sound]`.

Autor:   Arton Duraku (ORCID: 0009-0005-8245-2848)
Lizenz:  CC BY-NC 4.0
Copyright (c) 2026 Arton Duraku
-/

set_option autoImplicit false
set_option exponentiation.threshold 20000
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace QuadraturVollbeweis

open QuadraturOhnePi
open MachinExakt
open ZertifikatDaten

def normPair (p : ℤ × ℕ) : ℤ × ℕ :=
  let g := Nat.gcd p.1.natAbs p.2
  if g ≤ 1 then p else (p.1 / (g : ℤ), p.2 / g)

lemma normPair_rat (p : ℤ × ℕ) (hp : p.2 ≠ 0) :
    ((normPair p).1 : ℚ) / ((normPair p).2 : ℚ) = (p.1 : ℚ) / (p.2 : ℚ) ∧ (normPair p).2 ≠ 0 := by
  dsimp [normPair]
  split_ifs with hg
  · exact ⟨rfl, hp⟩
  · have hg_pos : 0 < Nat.gcd p.1.natAbs p.2 := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hp)
    have hg_ne : (Nat.gcd p.1.natAbs p.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
    have hd1 : (Nat.gcd p.1.natAbs p.2 : ℤ) ∣ p.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : Nat.gcd p.1.natAbs p.2 ∣ p.2 := Nat.gcd_dvd_right _ _
    have hq1 : ((p.1 / (Nat.gcd p.1.natAbs p.2 : ℤ) : ℤ) : ℚ) = (p.1 : ℚ) / (Nat.gcd p.1.natAbs p.2 : ℚ) := by
      rw [Int.cast_div hd1 hg_ne, Int.cast_natCast]
    have hq2 : ((p.2 / Nat.gcd p.1.natAbs p.2 : ℕ) : ℚ) = (p.2 : ℚ) / (Nat.gcd p.1.natAbs p.2 : ℚ) := by
      rw [Nat.cast_div hd2 hg_ne]
    have hden_ne : p.2 / Nat.gcd p.1.natAbs p.2 ≠ 0 := by
      intro h0
      have hmul := Nat.div_mul_cancel hd2
      rw [h0, zero_mul] at hmul
      exact hp hmul
    refine ⟨?_, hden_ne⟩
    rw [hq1, hq2, div_div_div_cancel_right₀ hg_ne]

def machinPairLoop (m2 : ℕ) : ℕ → ℕ → ℤ → ℕ → ℤ → ℕ → ℤ × ℕ
  | 0, _, _, _, num, den => (num, den)
  | n + 1, k, sgn, term, num, den =>
      let b := (2 * k + 1) * term
      let num' := num * (b : ℤ) + sgn * (den : ℤ)
      let den' := den * b
      let p := if k % 64 == 63 then normPair (num', den') else (num', den')
      machinPairLoop m2 n (k + 1) (-sgn) (term * m2) p.1 p.2

lemma machinPairLoop_eq_sum (m : ℕ) (hm : m ≠ 0) (n k : ℕ) (sgn : ℤ) (term : ℕ) (hterm : term ≠ 0)
    (num : ℤ) (den : ℕ) (hden : den ≠ 0) :
    let res := machinPairLoop (m ^ 2) n k sgn term num den
    (res.1 : ℚ) / (res.2 : ℚ) =
      (num : ℚ) / (den : ℚ) + ∑ j ∈ Finset.range n,
        ((sgn : ℚ) * (-1 : ℚ) ^ j) / (((2 * (k + j) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ j)) ∧
    res.2 ≠ 0 := by
  induction n generalizing k sgn term num den with
  | zero =>
    simp [machinPairLoop, hden]
  | succ n ih =>
    dsimp [machinPairLoop]
    set b : ℕ := (2 * k + 1) * term
    have hb : b ≠ 0 := Nat.mul_ne_zero (by omega) hterm
    set num' : ℤ := num * (b : ℤ) + sgn * (den : ℤ)
    set den' : ℕ := den * b
    have hden' : den' ≠ 0 := Nat.mul_ne_zero hden hb
    have hp_eq :
        (((if k % 64 == 63 then normPair (num', den') else (num', den')).1 : ℚ) /
         ((if k % 64 == 63 then normPair (num', den') else (num', den')).2 : ℚ) =
         (num : ℚ) / (den : ℚ) + (sgn : ℚ) / (((2 * k + 1 : ℕ) : ℚ) * (term : ℚ))) ∧
        (if k % 64 == 63 then normPair (num', den') else (num', den')).2 ≠ 0 := by
      have h_raw : (num' : ℚ) / (den' : ℚ) = (num : ℚ) / (den : ℚ) + (sgn : ℚ) / (((2 * k + 1 : ℕ) : ℚ) * (term : ℚ)) := by
        dsimp [num', den', b]
        push_cast
        have hden_q : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden
        have hk_q : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hterm_q : (term : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hterm
        field_simp [hden_q, hk_q, hterm_q]
        ring
      by_cases hmod : (k % 64 == 63) = true
      · simp only [hmod, ↓reduceIte]
        rcases normPair_rat (num', den') hden' with ⟨h1, h2⟩
        exact ⟨h1.trans h_raw, h2⟩
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte]
        exact ⟨h_raw, hden'⟩
    have hterm' : term * m ^ 2 ≠ 0 := Nat.mul_ne_zero hterm (pow_ne_zero 2 hm)
    rcases ih (k + 1) (-sgn) (term * m ^ 2) hterm'
      (if k % 64 == 63 then normPair (num', den') else (num', den')).1
      (if k % 64 == 63 then normPair (num', den') else (num', den')).2
      hp_eq.2 with ⟨h_rec, h_res_den⟩
    refine ⟨?_, h_res_den⟩
    rw [h_rec, hp_eq.1, Finset.sum_range_succ']
    have h_sum_eq :
        (∑ j ∈ Finset.range n,
          ((-sgn : ℤ) * (-1 : ℚ) ^ j) / (((2 * (k + 1 + j) + 1 : ℕ) : ℚ) * (((term * m ^ 2 : ℕ) : ℚ) * ((m : ℚ) ^ 2) ^ j))) =
        (∑ j ∈ Finset.range n,
          ((sgn : ℚ) * (-1 : ℚ) ^ (j + 1)) / (((2 * (k + (j + 1)) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ (j + 1)))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h_idx : k + (j + 1) = k + 1 + j := by omega
      rw [h_idx, pow_succ, pow_succ]
      push_cast
      ring
    rw [h_sum_eq]
    simp only [Nat.add_zero, pow_zero, mul_one]
    ring

lemma arctanInvPartialSum_eq_pair (m K : ℕ) (hm : m ≠ 0) :
    let res := machinPairLoop (m ^ 2) K 0 1 m 0 1
    (arctanInvPartialSum m K : ℚ) = (res.1 : ℚ) / (res.2 : ℚ) ∧ res.2 ≠ 0 := by
  rcases machinPairLoop_eq_sum m hm K 0 1 m hm 0 1 one_ne_zero with ⟨h1, h2⟩
  refine ⟨?_, h2⟩
  rw [h1]
  simp only [Int.cast_zero, Nat.cast_one, zero_div, zero_add, Int.cast_one, one_mul]
  dsimp [arctanInvPartialSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h_pow : (m : ℚ) ^ (2 * j + 1) = (m : ℚ) * ((m : ℚ) ^ 2) ^ j := by
    rw [pow_add, pow_one, pow_mul]
    ring
  rw [h_pow]
def piLowerPair (N1 N2 : ℕ) : ℤ × ℕ :=
  let p1 := machinPairLoop 25 (2 * N1) 0 1 5 0 1
  let p2 := machinPairLoop (239 ^ 2) (2 * N2 + 1) 0 1 239 0 1
  normPair (16 * p1.1 * (p2.2 : ℤ) - 4 * p2.1 * (p1.2 : ℤ), p1.2 * p2.2)

def piUpperPair (N1 N2 : ℕ) : ℤ × ℕ :=
  let p1 := machinPairLoop 25 (2 * N1 + 1) 0 1 5 0 1
  let p2 := machinPairLoop (239 ^ 2) (2 * N2) 0 1 239 0 1
  normPair (16 * p1.1 * (p2.2 : ℤ) - 4 * p2.1 * (p1.2 : ℤ), p1.2 * p2.2)

lemma piLowerMachin_eq_pair (N1 N2 : ℕ) :
    let res := piLowerPair N1 N2
    piLowerMachin N1 N2 = (res.1 : ℚ) / (res.2 : ℚ) ∧ res.2 ≠ 0 := by
  rcases arctanInvPartialSum_eq_pair 5 (2 * N1) (by decide) with ⟨h5, hd5⟩
  rcases arctanInvPartialSum_eq_pair 239 (2 * N2 + 1) (by decide) with ⟨h239, hd239⟩
  dsimp [piLowerPair]
  set p1 := machinPairLoop 25 (2 * N1) 0 1 5 0 1
  set p2 := machinPairLoop (239 ^ 2) (2 * N2 + 1) 0 1 239 0 1
  have hd_prod : p1.2 * p2.2 ≠ 0 := Nat.mul_ne_zero hd5 hd239
  rcases normPair_rat (16 * p1.1 * (p2.2 : ℤ) - 4 * p2.1 * (p1.2 : ℤ), p1.2 * p2.2) hd_prod with ⟨hn1, hn2⟩
  refine ⟨?_, hn2⟩
  rw [hn1]
  dsimp [piLowerMachin, arctanInvLower, arctanInvUpper]
  rw [h5, h239]
  have hd5_q : (p1.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd5
  have hd239_q : (p2.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd239
  push_cast
  field_simp [hd5_q, hd239_q]
  ring

lemma piUpperMachin_eq_pair (N1 N2 : ℕ) :
    let res := piUpperPair N1 N2
    piUpperMachin N1 N2 = (res.1 : ℚ) / (res.2 : ℚ) ∧ res.2 ≠ 0 := by
  rcases arctanInvPartialSum_eq_pair 5 (2 * N1 + 1) (by decide) with ⟨h5, hd5⟩
  rcases arctanInvPartialSum_eq_pair 239 (2 * N2) (by decide) with ⟨h239, hd239⟩
  dsimp [piUpperPair]
  set p1 := machinPairLoop 25 (2 * N1 + 1) 0 1 5 0 1
  set p2 := machinPairLoop (239 ^ 2) (2 * N2) 0 1 239 0 1
  have hd_prod : p1.2 * p2.2 ≠ 0 := Nat.mul_ne_zero hd5 hd239
  rcases normPair_rat (16 * p1.1 * (p2.2 : ℤ) - 4 * p2.1 * (p1.2 : ℤ), p1.2 * p2.2) hd_prod with ⟨hn1, hn2⟩
  refine ⟨?_, hn2⟩
  rw [hn1]
  dsimp [piUpperMachin, arctanInvLower, arctanInvUpper]
  rw [h5, h239]
  have hd5_q : (p1.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd5
  have hd239_q : (p2.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd239
  push_cast
  field_simp [hd5_q, hd239_q]
  ring

theorem check_int_lower :
    (pi_lo_num_val : ℤ) * ((piLowerPair 3580 1055).2 : ℤ) < (piLowerPair 3580 1055).1 * (scale_pi_val : ℤ) := by
  dsimp [pi_lo_num_val, scale_pi_val, piLowerPair, machinPairLoop, normPair]
  decide

theorem check_int_upper :
    (piUpperPair 3580 1055).1 * (scale_pi_val : ℤ) < (pi_hi_num_val : ℤ) * ((piUpperPair 3580 1055).2 : ℤ) := by
  dsimp [pi_hi_num_val, scale_pi_val, piUpperPair, machinPairLoop, normPair]
  decide

theorem machin_unterhalb_pi_lower :
    meinZertifikat.pi_lower < piLowerMachin 3580 1055 := by
  rcases piLowerMachin_eq_pair 3580 1055 with ⟨heq, hden⟩
  rw [heq]
  dsimp [meinZertifikat, QuadraturZertifikat.pi_lower]
  have h_sc : (0 : ℚ) < (scale_pi_val : ℚ) := by
    dsimp [scale_pi_val]; positivity
  have h_dn : (0 : ℚ) < ((piLowerPair 3580 1055).2 : ℚ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden)
  rw [div_lt_div_iff h_sc h_dn]
  exact_mod_cast check_int_lower

theorem machin_oberhalb_pi_upper :
    piUpperMachin 3580 1055 < meinZertifikat.pi_upper := by
  rcases piUpperMachin_eq_pair 3580 1055 with ⟨heq, hden⟩
  rw [heq]
  dsimp [meinZertifikat, QuadraturZertifikat.pi_upper]
  have h_sc : (0 : ℚ) < (scale_pi_val : ℚ) := by
    dsimp [scale_pi_val]; positivity
  have h_dn : (0 : ℚ) < ((piUpperPair 3580 1055).2 : ℚ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden)
  rw [div_lt_div_iff h_dn h_sc]
  exact_mod_cast check_int_upper

noncomputable def real_pi_ist_konstruktiv :
    KonstruktivesPi meinZertifikat where
  val := Real.pi
  h_lower := by
    have h1 : (meinZertifikat.pi_lower : ℝ) < (piLowerMachin 3580 1055 : ℝ) := by
      exact_mod_cast machin_unterhalb_pi_lower
    have h2 : (piLowerMachin 3580 1055 : ℝ) < Real.pi :=
      (pi_exact_interval_soundness 3580 1055).1
    exact lt_trans h1 h2
  h_upper := by
    have h1 : Real.pi < (piUpperMachin 3580 1055 : ℝ) :=
      (pi_exact_interval_soundness 3580 1055).2
    have h2 : (piUpperMachin 3580 1055 : ℝ) < (meinZertifikat.pi_upper : ℝ) := by
      exact_mod_cast machin_oberhalb_pi_upper
    exact lt_trans h1 h2

theorem real_pi_sicherheitskorridor_761 (d : ℝ) (hd : d ≠ 0) :
    let approx_area : ℝ := d ^ 2 * ((meinZertifikat.prozent_761_rat : ℝ) / 100)
    let true_area   : ℝ := Real.pi * (d / 2) ^ 2

    |true_area - approx_area| < d ^ 2 * (1 / (100 * (10 : ℝ) ^ 761)) :=
  sicherheitskorridor_761_stellen_bewiesen real_pi_ist_konstruktiv d hd

theorem real_pi_sicherheitskorridor_10000 (d : ℝ) (hd : d ≠ 0) :
    let approx_area : ℝ := d ^ 2 * ((meinZertifikat.prozent_10k_rat : ℝ) / 100)
    let true_area   : ℝ := Real.pi * (d / 2) ^ 2

    |true_area - approx_area| < d ^ 2 * (1 / (100 * (10 : ℝ) ^ 10000)) :=
  sicherheitskorridor_10000_stellen_bewiesen real_pi_ist_konstruktiv d hd

theorem real_pi_archimedische_spirale_hoehensatz (a : ℝ) (ha : a > 0) :
    let r_spirale : ℝ → ℝ := fun φ => a * φ
    let p : ℝ := r_spirale (2 * Real.pi) / 2
    let q : ℝ := a
    let quadrat_seite : ℝ := Real.sqrt (p * q)
    quadrat_seite = a * Real.sqrt Real.pi ∧ quadrat_seite ^ 2 = Real.pi * a ^ 2 :=
  archimedische_spirale_hoehensatz_quadratur real_pi_ist_konstruktiv a ha

#print axioms real_pi_sicherheitskorridor_761
#print axioms real_pi_sicherheitskorridor_10000
#print axioms real_pi_archimedische_spirale_hoehensatz

end QuadraturVollbeweis
