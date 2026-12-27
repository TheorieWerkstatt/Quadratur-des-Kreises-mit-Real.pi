import QuadraturOhnePi
import Zertifikat
import MachinExakt

/-
Formale Verifikation der Quadratur des Kreises in Lean 4 (Modul 4: Vollbeweis ohne Axiome)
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

def machinLoop (m2 : ℚ) : ℕ → ℕ → ℚ → ℚ → ℚ → ℚ
  | 0, _, _, _, acc => acc
  | n + 1, k, sgn, term, acc =>
      let cur := sgn / (((2 * k + 1 : ℕ) : ℚ) * term)
      machinLoop m2 n (k + 1) (-sgn) (term * m2) (acc + cur)

lemma machinLoop_eq_sum (m : ℕ) (n k : ℕ) (sgn term acc : ℚ) :
    machinLoop ((m : ℚ) ^ 2) n k sgn term acc =
      acc + ∑ j ∈ Finset.range n,
        (sgn * (-1 : ℚ) ^ j) / (((2 * (k + j) + 1 : ℕ) : ℚ) * (term * ((m : ℚ) ^ 2) ^ j)) := by
  induction n generalizing k sgn term acc with
  | zero =>
    simp [machinLoop]
  | succ n ih =>
    rw [machinLoop, ih, Finset.sum_range_succ']
    have h_sum_eq :
        (∑ j ∈ Finset.range n,
          (-sgn * (-1 : ℚ) ^ j) / (((2 * (k + 1 + j) + 1 : ℕ) : ℚ) * (term * (m : ℚ) ^ 2 * ((m : ℚ) ^ 2) ^ j))) =
        (∑ j ∈ Finset.range n,
          (sgn * (-1 : ℚ) ^ (j + 1)) / (((2 * (k + (j + 1)) + 1 : ℕ) : ℚ) * (term * ((m : ℚ) ^ 2) ^ (j + 1)))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h_idx : k + (j + 1) = k + 1 + j := by omega
      rw [h_idx, pow_succ, pow_succ]
      ring
    rw [h_sum_eq]
    simp only [Nat.add_zero, pow_zero, mul_one]
    ring

lemma arctanInvPartialSum_eq_loop (m K : ℕ) :
    arctanInvPartialSum m K = machinLoop ((m : ℚ) ^ 2) K 0 1 (m : ℚ) 0 := by
  rw [machinLoop_eq_sum, zero_add]
  dsimp [arctanInvPartialSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h_pow : (m : ℚ) ^ (2 * j + 1) = (m : ℚ) * ((m : ℚ) ^ 2) ^ j := by
    rw [pow_add, pow_one, pow_mul]
    ring
  rw [zero_add, one_mul, h_pow]

def piLowerFast (N1 N2 : ℕ) : ℚ :=
  16 * machinLoop 25 (2 * N1) 0 1 5 0 - 4 * machinLoop (239 ^ 2) (2 * N2 + 1) 0 1 239 0

def piUpperFast (N1 N2 : ℕ) : ℚ :=
  16 * machinLoop 25 (2 * N1 + 1) 0 1 5 0 - 4 * machinLoop (239 ^ 2) (2 * N2) 0 1 239 0

lemma piLowerMachin_eq_fast (N1 N2 : ℕ) :
    piLowerMachin N1 N2 = piLowerFast N1 N2 := by
  dsimp [piLowerMachin, piLowerFast, arctanInvLower, arctanInvUpper]
  rw [arctanInvPartialSum_eq_loop 5, arctanInvPartialSum_eq_loop 239]
  norm_num

lemma piUpperMachin_eq_fast (N1 N2 : ℕ) :
    piUpperMachin N1 N2 = piUpperFast N1 N2 := by
  dsimp [piUpperMachin, piUpperFast, arctanInvLower, arctanInvUpper]
  rw [arctanInvPartialSum_eq_loop 5, arctanInvPartialSum_eq_loop 239]
  norm_num
theorem machin_unterhalb_pi_lower (cert : QuadraturZertifikat)
    (h_cert : cert.pi_lower < piLowerFast 3580 1055) :
    cert.pi_lower < piLowerMachin 3580 1055 := by
  rw [piLowerMachin_eq_fast]
  exact h_cert

theorem machin_oberhalb_pi_upper (cert : QuadraturZertifikat)
    (h_cert : piUpperFast 3580 1055 < cert.pi_upper) :
    piUpperMachin 3580 1055 < cert.pi_upper := by
  rw [piUpperMachin_eq_fast]
  exact h_cert

noncomputable def real_pi_ist_konstruktiv (cert : QuadraturZertifikat)
    (h_lo : cert.pi_lower < piLowerFast 3580 1055)
    (h_hi : piUpperFast 3580 1055 < cert.pi_upper) :
    KonstruktivesPi cert where
  val := Real.pi
  h_lower := by
    have h1 : (cert.pi_lower : ℝ) < (piLowerMachin 3580 1055 : ℝ) := by
      exact_mod_cast machin_unterhalb_pi_lower cert h_lo
    have h2 : (piLowerMachin 3580 1055 : ℝ) < Real.pi :=
      (pi_exact_interval_soundness 3580 1055).1
    exact lt_trans h1 h2
  h_upper := by
    have h1 : Real.pi < (piUpperMachin 3580 1055 : ℝ) :=
      (pi_exact_interval_soundness 3580 1055).2
    have h2 : (piUpperMachin 3580 1055 : ℝ) < (cert.pi_upper : ℝ) := by
      exact_mod_cast machin_oberhalb_pi_upper cert h_hi
    exact lt_trans h1 h2

theorem real_pi_sicherheitskorridor_761 (cert : QuadraturZertifikat)
    (h_lo : cert.pi_lower < piLowerFast 3580 1055)
    (h_hi : piUpperFast 3580 1055 < cert.pi_upper)
    (d : ℝ) (hd : d ≠ 0) :
    let approx_area : ℝ := d ^ 2 * ((cert.prozent_761_rat : ℝ) / 100)
    let true_area   : ℝ := Real.pi * (d / 2) ^ 2

    |true_area - approx_area| < d ^ 2 * (1 / (100 * (10 : ℝ) ^ 761)) :=
  sicherheitskorridor_761_stellen_bewiesen (real_pi_ist_konstruktiv cert h_lo h_hi) d hd

theorem real_pi_sicherheitskorridor_10000 (cert : QuadraturZertifikat)
    (h_lo : cert.pi_lower < piLowerFast 3580 1055)
    (h_hi : piUpperFast 3580 1055 < cert.pi_upper)
    (d : ℝ) (hd : d ≠ 0) :
    let approx_area : ℝ := d ^ 2 * ((cert.prozent_10k_rat : ℝ) / 100)
    let true_area   : ℝ := Real.pi * (d / 2) ^ 2

    |true_area - approx_area| < d ^ 2 * (1 / (100 * (10 : ℝ) ^ 10000)) :=
  sicherheitskorridor_10000_stellen_bewiesen (real_pi_ist_konstruktiv cert h_lo h_hi) d hd

theorem real_pi_archimedische_spirale_hoehensatz (cert : QuadraturZertifikat)
    (h_lo : cert.pi_lower < piLowerFast 3580 1055)
    (h_hi : piUpperFast 3580 1055 < cert.pi_upper)
    (a : ℝ) (ha : a > 0) :
    let r_spirale : ℝ → ℝ := fun φ => a * φ
    let p : ℝ := r_spirale (2 * Real.pi) / 2
    let q : ℝ := a
    let quadrat_seite : ℝ := Real.sqrt (p * q)
    quadrat_seite = a * Real.sqrt Real.pi ∧ quadrat_seite ^ 2 = Real.pi * a ^ 2 :=
  archimedische_spirale_hoehensatz_quadratur (real_pi_ist_konstruktiv cert h_lo h_hi) a ha

#print axioms real_pi_sicherheitskorridor_761
#print axioms real_pi_sicherheitskorridor_10000
#print axioms real_pi_archimedische_spirale_hoehensatz
#check @zertifikat_10000_stellen


end QuadraturVollbeweis
