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
      exact hp hmul.symm
    refine ⟨?_, hden_ne⟩
    rw [hq1, hq2, div_div_div_cancel_right₀ hg_ne]

def smallLoop (m2 : ℕ) : ℕ → ℕ → ℤ → ℕ → ℤ → ℕ → ℕ × ℤ × ℕ × ℤ × ℕ
  | 0, k, sgn, term, num, den => (k, sgn, term, num, den)
  | n + 1, k, sgn, term, num, den =>
      let b := (2 * k + 1) * term
      smallLoop m2 n (k + 1) (-sgn) (term * m2) (num * (b : ℤ) + sgn * (den : ℤ)) (den * b)

def blockLoop (m2 bSize : ℕ) : ℕ → ℕ → ℤ → ℕ → ℤ → ℕ → ℤ × ℕ
  | 0, _, _, _, num, den => (num, den)
  | B + 1, k, sgn, term, num, den =>
      let r := smallLoop m2 bSize k sgn term num den
      let p := normPair (r.2.2.2.1, r.2.2.2.2)
      blockLoop m2 bSize B r.1 r.2.1 r.2.2.1 p.1 p.2

lemma smallLoop_spec (m : ℕ) (hm : m ≠ 0) (n k : ℕ) (sgn : ℤ) (term : ℕ) (hterm : term ≠ 0)
    (num : ℤ) (den : ℕ) (hden : den ≠ 0) :
    let r := smallLoop (m ^ 2) n k sgn term num den
    r.1 = k + n ∧
    r.2.1 = sgn * (-1) ^ n ∧
    r.2.2.1 = term * (m ^ 2) ^ n ∧
    r.2.2.1 ≠ 0 ∧
    r.2.2.2.2 ≠ 0 ∧
    (r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) =
      (num : ℚ) / (den : ℚ) + ∑ j ∈ Finset.range n,
        ((sgn : ℚ) * (-1 : ℚ) ^ j) / (((2 * (k + j) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ j)) := by
  induction n generalizing k sgn term num den with
  | zero =>
    simp [smallLoop, hterm, hden]
  | succ n ih =>
    dsimp [smallLoop]
    set b : ℕ := (2 * k + 1) * term
    have hb : b ≠ 0 := Nat.mul_ne_zero (by omega) hterm
    set num' : ℤ := num * (b : ℤ) + sgn * (den : ℤ)
    set den' : ℕ := den * b
    have hden' : den' ≠ 0 := Nat.mul_ne_zero hden hb
    have hterm' : term * m ^ 2 ≠ 0 := Nat.mul_ne_zero hterm (pow_ne_zero 2 hm)
    rcases ih (k + 1) (-sgn) (term * m ^ 2) hterm' num' den' hden' with ⟨hk, hsgn, htm, htm_ne, hdn_ne, hsum⟩
    refine ⟨?_, ?_, ?_, htm_ne, hdn_ne, ?_⟩
    · omega
    · rw [hsgn, pow_succ]; ring
    · rw [htm, pow_succ]; ring
    · rw [hsum, Finset.sum_range_succ']
      have h_step : (num' : ℚ) / (den' : ℚ) =
          (num : ℚ) / (den : ℚ) + ((sgn : ℚ) * (-1 : ℚ) ^ 0) / (((2 * (k + 0) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ 0)) := by
        dsimp [num', den', b]
        simp only [Nat.add_zero, pow_zero, mul_one]
        push_cast
        have hden_q : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden
        have hk_q : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hterm_q : (term : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hterm
        field_simp [hden_q, hk_q, hterm_q]
      have h_rest :
          (∑ j ∈ Finset.range n,
            (((-sgn : ℤ) : ℚ) * (-1 : ℚ) ^ j) / (((2 * (k + 1 + j) + 1 : ℕ) : ℚ) * (((term * m ^ 2 : ℕ) : ℚ) * ((m : ℚ) ^ 2) ^ j))) =
          (∑ j ∈ Finset.range n,
            ((sgn : ℚ) * (-1 : ℚ) ^ (j + 1)) / (((2 * (k + (j + 1)) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ (j + 1)))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h_idx : k + (j + 1) = k + 1 + j := by omega
        rw [h_idx, pow_succ, pow_succ]
        push_cast
        ring
      rw [h_step, h_rest]
      ring

lemma blockLoop_spec (m : ℕ) (hm : m ≠ 0) (bSize B k : ℕ) (sgn : ℤ) (term : ℕ) (hterm : term ≠ 0)
    (num : ℤ) (den : ℕ) (hden : den ≠ 0) :
    let res := blockLoop (m ^ 2) bSize B k sgn term num den
    (res.1 : ℚ) / (res.2 : ℚ) =
      (num : ℚ) / (den : ℚ) + ∑ j ∈ Finset.range (B * bSize),
        ((sgn : ℚ) * (-1 : ℚ) ^ j) / (((2 * (k + j) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ j)) ∧
    res.2 ≠ 0 := by
  induction B generalizing k sgn term num den with
  | zero =>
    simp [blockLoop, hden]
  | succ B ih =>
    dsimp [blockLoop]
    rcases smallLoop_spec m hm bSize k sgn term hterm num den hden with ⟨hk, hsgn, htm, htm_ne, hdn_ne, hsum⟩
    set r := smallLoop (m ^ 2) bSize k sgn term num den
    rcases normPair_rat (r.2.2.2.1, r.2.2.2.2) hdn_ne with ⟨hnp_rat, hnp_den⟩
    rcases ih r.1 r.2.1 r.2.2.1 htm_ne (normPair (r.2.2.2.1, r.2.2.2.2)).1 (normPair (r.2.2.2.1, r.2.2.2.2)).2 hnp_den with ⟨hrec, hrec_den⟩
    refine ⟨?_, hrec_den⟩
    rw [hrec, hnp_rat, hsum, add_assoc]
    congr 1
    have h_split : (B + 1) * bSize = bSize + B * bSize := by ring
    rw [h_split, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hk, hsgn, htm]
    have h_idx : k + (bSize + j) = k + bSize + j := by omega
    rw [h_idx, pow_add, pow_add]
    push_cast
    ring

lemma arctanInvPartialSum_eq_block (m bSize B : ℕ) (hm : m ≠ 0) :
    let res := blockLoop (m ^ 2) bSize B 0 1 m 0 1
    arctanInvPartialSum m (B * bSize) = (res.1 : ℚ) / (res.2 : ℚ) ∧ res.2 ≠ 0 := by
  rcases blockLoop_spec m hm bSize B 0 1 m hm 0 1 one_ne_zero with ⟨h1, h2⟩
  refine ⟨?_, h2⟩
  rw [h1]
  simp only [Int.cast_zero, Nat.cast_one, zero_div, zero_add, Int.cast_one, one_mul]
  dsimp [arctanInvPartialSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h_pow : (m : ℚ) ^ (2 * j + 1) = (m : ℚ) * ((m : ℚ) ^ 2) ^ j := by
    rw [pow_add, pow_one, pow_mul]
    ring
  rw [h_pow]
lemma blockLoop_step (m2 bSize B k : ℕ) (sgn : ℤ) (term : ℕ) (num : ℤ) (den : ℕ)
    (k' : ℕ) (sgn' : ℤ) (term' : ℕ) (num' : ℤ) (den' : ℕ)
    (h : (let r := smallLoop m2 bSize k sgn term num den
          let p := normPair (r.2.2.2.1, r.2.2.2.2)
          (r.1, r.2.1, r.2.2.1, p.1, p.2)) = (k', sgn', term', num', den')) :
    blockLoop m2 bSize (B + 1) k sgn term num den =
      blockLoop m2 bSize B k' sgn' term' num' den' := by
  dsimp [blockLoop]
  have hk : (smallLoop m2 bSize k sgn term num den).1 = k' := congrArg Prod.fst h
  have hs : (smallLoop m2 bSize k sgn term num den).2.1 = sgn' := congrArg (fun x => x.2.1) h
  have ht : (smallLoop m2 bSize k sgn term num den).2.2.1 = term' := congrArg (fun x => x.2.2.1) h
  have hn : (normPair ((smallLoop m2 bSize k sgn term num den).2.2.2.1,
      (smallLoop m2 bSize k sgn term num den).2.2.2.2)).1 = num' := congrArg (fun x => x.2.2.2.1) h
  have hd : (normPair ((smallLoop m2 bSize k sgn term num den).2.2.2.1,
      (smallLoop m2 bSize k sgn term num den).2.2.2.2)).2 = den' := congrArg (fun x => x.2.2.2.2) h
  rw [hk, hs, ht, hn, hd]

lemma blockLoop_split (m2 bSize B1 B2 k : ℕ) (sgn : ℤ) (term : ℕ) (num : ℤ) (den : ℕ)
    (k' : ℕ) (sgn' : ℤ) (term' : ℕ) (num' : ℤ) (den' : ℕ)
    (h : blockLoop m2 bSize B1 k sgn term num den = blockLoop m2 bSize 0 k' sgn' term' num' den') :
    blockLoop m2 bSize (B1 + B2) k sgn term num den =
      blockLoop m2 bSize B2 k' sgn' term' num' den' := by
  induction B1 generalizing k sgn term num den with
  | zero =>
    dsimp [blockLoop] at h ⊢
    rcases h with ⟨h1, h2⟩
    subst h1; subst h2
    rfl
  | succ B1 ih =>
    rw [Nat.succ_add]
    dsimp [blockLoop] at h ⊢
    exact ih _ _ _ _ _ h

elab "eval_60" : tactic => do
  for _ in [0:60] do
    try
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        rw [blockLoop_step (h := by norm_num [smallLoop, normPair])]
      ))
    catch _ =>
      break

elab "eval_all_chunks" : tactic => do
  for _ in [0:15] do
    try
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        rw [blockLoop_split (B1 := 60) (h := by eval_60)]
      ))
    catch _ =>
      break
  eval_60
  Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp [blockLoop]))

def piLowerPair : ℤ × ℕ :=
  let p1 := blockLoop (5 ^ 2) 10 720 0 1 5 0 1
  let p2 := blockLoop (239 ^ 2) 15 141 0 1 239 0 1
  normPair (16 * p1.1 * (p2.2 : ℤ) - 4 * p2.1 * (p1.2 : ℤ), p1.2 * p2.2)

def piUpperPair : ℤ × ℕ :=
  let p1 := blockLoop (5 ^ 2) 11 657 0 1 5 0 1
  let p2 := blockLoop (239 ^ 2) 10 210 0 1 239 0 1
  normPair (16 * p1.1 * (p2.2 : ℤ) - 4 * p2.1 * (p1.2 : ℤ), p1.2 * p2.2)

lemma piLowerMachin_eq_pair :
    piLowerMachin 3600 1057 = (piLowerPair.1 : ℚ) / (piLowerPair.2 : ℚ) ∧ piLowerPair.2 ≠ 0 := by
  have h5 := arctanInvPartialSum_eq_block 5 10 720 (by decide)
  have h239 := arctanInvPartialSum_eq_block 239 15 141 (by decide)
  set p1 := blockLoop (5 ^ 2) 10 720 0 1 5 0 1
  set p2 := blockLoop (239 ^ 2) 15 141 0 1 239 0 1
  have hd_prod : p1.2 * p2.2 ≠ 0 := Nat.mul_ne_zero h5.2 h239.2
  rcases normPair_rat (16 * p1.1 * (p2.2 : ℤ) - 4 * p2.1 * (p1.2 : ℤ), p1.2 * p2.2) hd_prod with ⟨hn1, hn2⟩
  have h_pair_eq : piLowerPair = normPair (16 * p1.1 * (p2.2 : ℤ) - 4 * p2.1 * (p1.2 : ℤ), p1.2 * p2.2) := rfl
  rw [h_pair_eq]
  refine ⟨?_, hn2⟩
  rw [hn1]
  dsimp [piLowerMachin, arctanInvLower, arctanInvUpper]
  have h5' : arctanInvPartialSum 5 (2 * 3600) = (p1.1 : ℚ) / (p1.2 : ℚ) := h5.1
  have h239' : arctanInvPartialSum 239 (2 * 1057 + 1) = (p2.1 : ℚ) / (p2.2 : ℚ) := h239.1
  rw [h5', h239']
  have hd5_q : (p1.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h5.2
  have hd239_q : (p2.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h239.2
  push_cast
  field_simp [hd5_q, hd239_q]
  ring

lemma piUpperMachin_eq_pair :
    piUpperMachin 3613 1050 = (piUpperPair.1 : ℚ) / (piUpperPair.2 : ℚ) ∧ piUpperPair.2 ≠ 0 := by
  have h5 := arctanInvPartialSum_eq_block 5 11 657 (by decide)
  have h239 := arctanInvPartialSum_eq_block 239 10 210 (by decide)
  set p1 := blockLoop (5 ^ 2) 11 657 0 1 5 0 1
  set p2 := blockLoop (239 ^ 2) 10 210 0 1 239 0 1
  have hd_prod : p1.2 * p2.2 ≠ 0 := Nat.mul_ne_zero h5.2 h239.2
  rcases normPair_rat (16 * p1.1 * (p2.2 : ℤ) - 4 * p2.1 * (p1.2 : ℤ), p1.2 * p2.2) hd_prod with ⟨hn1, hn2⟩
  have h_pair_eq : piUpperPair = normPair (16 * p1.1 * (p2.2 : ℤ) - 4 * p2.1 * (p1.2 : ℤ), p1.2 * p2.2) := rfl
  rw [h_pair_eq]
  refine ⟨?_, hn2⟩
  rw [hn1]
  dsimp [piUpperMachin, arctanInvLower, arctanInvUpper]
  have h5' : arctanInvPartialSum 5 (2 * 3613 + 1) = (p1.1 : ℚ) / (p1.2 : ℚ) := h5.1
  have h239' : arctanInvPartialSum 239 (2 * 1050) = (p2.1 : ℚ) / (p2.2 : ℚ) := h239.1
  rw [h5', h239']
  have hd5_q : (p1.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h5.2
  have hd239_q : (p2.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h239.2
  push_cast
  field_simp [hd5_q, hd239_q]
  ring

lemma eval_p1_lower : ∃ r, blockLoop 25 10 720 0 1 5 0 1 = r := by
  refine ⟨?_, ?_⟩
  eval_all_chunks

lemma eval_p2_lower : ∃ r, blockLoop 57121 15 141 0 1 239 0 1 = r := by
  refine ⟨?_, ?_⟩
  eval_all_chunks

lemma eval_p1_upper : ∃ r, blockLoop 25 11 657 0 1 5 0 1 = r := by
  refine ⟨?_, ?_⟩
  eval_all_chunks

lemma eval_p2_upper : ∃ r, blockLoop 57121 10 210 0 1 239 0 1 = r := by
  refine ⟨?_, ?_⟩
  eval_all_chunks

theorem check_int_lower :
    (pi_lo_num_val : ℤ) * (piLowerPair.2 : ℤ) < piLowerPair.1 * (scale_pi_val : ℤ) := by
  dsimp [piLowerPair]
  rw [eval_p1_lower.choose_spec, eval_p2_lower.choose_spec]
  norm_num [pi_lo_num_val, scale_pi_val, normPair]

theorem check_int_upper :
    piUpperPair.1 * (scale_pi_val : ℤ) < (pi_hi_num_val : ℤ) * (piUpperPair.2 : ℤ) := by
  dsimp [piUpperPair]
  rw [eval_p1_upper.choose_spec, eval_p2_upper.choose_spec]
  norm_num [pi_hi_num_val, scale_pi_val, normPair]

theorem machin_unterhalb_pi_lower :
    meinZertifikat.pi_lower < piLowerMachin 3600 1057 := by
  rcases piLowerMachin_eq_pair with ⟨heq, hden⟩
  rw [heq]
  dsimp [meinZertifikat, QuadraturZertifikat.pi_lower]
  have h_sc : (0 : ℚ) < (scale_pi_val : ℚ) := by
    dsimp [scale_pi_val]; positivity
  have h_dn : (0 : ℚ) < (piLowerPair.2 : ℚ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden)
  rw [div_lt_div_iff₀ h_sc h_dn]
  exact_mod_cast check_int_lower

theorem machin_oberhalb_pi_upper :
    piUpperMachin 3613 1050 < meinZertifikat.pi_upper := by
  rcases piUpperMachin_eq_pair with ⟨heq, hden⟩
  rw [heq]
  dsimp [meinZertifikat, QuadraturZertifikat.pi_upper]
  have h_sc : (0 : ℚ) < (scale_pi_val : ℚ) := by
    dsimp [scale_pi_val]; positivity
  have h_dn : (0 : ℚ) < (piUpperPair.2 : ℚ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden)
  rw [div_lt_div_iff₀ h_dn h_sc]
  exact_mod_cast check_int_upper

noncomputable def real_pi_ist_konstruktiv :
    KonstruktivesPi meinZertifikat where
  val := Real.pi
  h_lower := by
    have h1 : (meinZertifikat.pi_lower : ℝ) < (piLowerMachin 3600 1057 : ℝ) := by
      exact_mod_cast machin_unterhalb_pi_lower
    have h2 : (piLowerMachin 3600 1057 : ℝ) < Real.pi :=
      (pi_exact_interval_soundness 3600 1057).1
    exact lt_trans h1 h2
  h_upper := by
    have h1 : Real.pi < (piUpperMachin 3613 1050 : ℝ) :=
      (pi_exact_interval_soundness 3613 1050).2
    have h2 : (piUpperMachin 3613 1050 : ℝ) < (meinZertifikat.pi_upper : ℝ) := by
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


