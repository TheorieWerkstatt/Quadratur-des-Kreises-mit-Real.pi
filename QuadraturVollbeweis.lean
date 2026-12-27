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

/-- Schnelle binäre 10er-Potenz über Tiefe `d` (Rekursionstiefe O(log₂ e) ≤ 14 statt O(e) = 10050!) -/
def fastPow10Aux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, e =>
      if e = 0 then 1
      else
        let half := fastPow10Aux d (e / 2)
        let sq := half * half
        if e % 2 = 0 then sq else 10 * sq

lemma fastPow10Aux_eq (d e : ℕ) (he : e < 2 ^ d) : fastPow10Aux d e = 10 ^ e := by
  induction d generalizing e with
  | zero =>
    have : e = 0 := by omega
    subst this; rfl
  | succ d ih =>
    dsimp [fastPow10Aux]
    split_ifs with h0 hmod
    · subst h0; rfl
    · have hlt : e / 2 < 2 ^ d := by
        rw [pow_succ'] at he; omega
      rw [ih (e / 2) hlt, ← pow_add]
      congr 1; omega
    · have hlt : e / 2 < 2 ^ d := by
        rw [pow_succ'] at he; omega
      rw [ih (e / 2) hlt, ← pow_succ, ← pow_add]
      congr 1; omega

def fastPow10 (e : ℕ) : ℕ := fastPow10Aux 15 e

lemma fastPow10_eq_10050 : fastPow10 10050 = 10 ^ 10050 :=
  fastPow10Aux_eq 15 10050 (by decide)

lemma fastPow10_eq_10020 : fastPow10 10020 = 10 ^ 10020 :=
  fastPow10Aux_eq 15 10020 (by decide)

/-- Festkomma-Skalierung mit fastPow10 10050 -/
def FScale : ℕ := fastPow10 10050

lemma FScale_eq_pow : FScale = 10 ^ 10050 := fastPow10_eq_10050

lemma FScale_pos : (0 : ℚ) < (FScale : ℚ) := by
  rw [FScale_eq_pow]; positivity

/-- Exakter innerer Schleifenschritt für 10 bzw. 15 Terme (nur ~100-stellige Zahlen!) -/
def smallLoop (m2 : ℕ) : ℕ → ℕ → ℤ → ℕ → ℤ → ℕ → ℕ × ℤ × ℕ × ℤ × ℕ
  | 0, k, sgn, term, num, den => (k, sgn, term, num, den)
  | n + 1, k, sgn, term, num, den =>
      let b := (2 * k + 1) * term
      smallLoop m2 n (k + 1) (-sgn) (term * m2) (num * (b : ℤ) + sgn * (den : ℤ)) (den * b)

/-- Ein Block berechnet die Blocksumme als kleinen Bruch (num, den) und skaliert sofort auf FScale -/
def oneBlockFixed (m2 bSize k : ℕ) (sgn : ℤ) (term : ℕ) (acc : ℤ) : ℕ × ℤ × ℕ × ℤ :=
  let r := smallLoop m2 bSize k sgn term 0 1
  let delta : ℤ := (r.2.2.2.1 * (FScale : ℤ)) / (r.2.2.2.2 : ℤ)
  (r.1, r.2.1, r.2.2.1, acc + delta)

def blockStateFixed (m2 bSize : ℕ) : ℕ → ℕ → ℤ → ℕ → ℤ → ℕ × ℤ × ℕ × ℤ
  | 0, k, sgn, term, acc => (k, sgn, term, acc)
  | B + 1, k, sgn, term, acc =>
      let s := oneBlockFixed m2 bSize k sgn term acc
      blockStateFixed m2 bSize B s.1 s.2.1 s.2.2.1 s.2.2.2

lemma blockStateFixed_add (m2 bSize B1 B2 k : ℕ) (sgn : ℤ) (term : ℕ) (acc : ℤ) :
    blockStateFixed m2 bSize (B1 + B2) k sgn term acc =
      let s := blockStateFixed m2 bSize B1 k sgn term acc
      blockStateFixed m2 bSize B2 s.1 s.2.1 s.2.2.1 s.2.2.2 := by
  induction B1 generalizing k sgn term acc with
  | zero => simp [blockStateFixed]
  | succ B1 ih =>
    rw [Nat.succ_add]
    dsimp [blockStateFixed]
    exact ih _ _ _ _

/-- Binärer Baum der Tiefe 10 über Festkommazahlen (konstant 10.050 Stellen, C-Stack-Tiefe 10) -/
def blockTreeFixed (m2 bSize : ℕ) : ℕ → ℕ → ℕ → ℤ → ℕ → ℤ → ℕ × ℤ × ℕ × ℤ
  | 0, B, k, sgn, term, acc => blockStateFixed m2 bSize B k sgn term acc
  | d + 1, B, k, sgn, term, acc =>
      if B ≤ 1 then
        blockStateFixed m2 bSize B k sgn term acc
      else
        let half := B / 2
        let s := blockTreeFixed m2 bSize d half k sgn term acc
        blockTreeFixed m2 bSize d (B - half) s.1 s.2.1 s.2.2.1 s.2.2.2

lemma blockTreeFixed_eq_blockStateFixed (m2 bSize d B k : ℕ) (sgn : ℤ) (term : ℕ) (acc : ℤ) :
    blockTreeFixed m2 bSize d B k sgn term acc = blockStateFixed m2 bSize B k sgn term acc := by
  induction d generalizing B k sgn term acc with
  | zero => rfl
  | succ d ih =>
    dsimp [blockTreeFixed]
    split_ifs with hB
    · rfl
    · rw [ih, ih]
      have hsplit : B / 2 + (B - B / 2) = B := by omega
      conv_rhs => rw [← hsplit, blockStateFixed_add]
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

lemma int_ediv_bounds (a : ℤ) (b : ℕ) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) - 1 < ((a / (b : ℤ) : ℤ) : ℚ) ∧
    ((a / (b : ℤ) : ℤ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  have hb_z : (0 : ℤ) < (b : ℤ) := Int.ofNat_lt.mpr hb
  have hb_q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have h1 : (a / (b : ℤ)) * (b : ℤ) ≤ a := Int.ediv_mul_le a (ne_of_gt hb_z)
  have h2 : a < (a / (b : ℤ) + 1) * (b : ℤ) := by
    have hmod := Int.emod_lt_of_pos a hb_z
    have hdivmod := Int.ediv_add_emod a (b : ℤ)
    linarith
  have h1q : (((a / (b : ℤ) : ℤ) : ℚ)) * (b : ℚ) ≤ (a : ℚ) := by exact_mod_cast h1
  have h2q : (a : ℚ) < (((a / (b : ℤ) : ℤ) : ℚ) + 1) * (b : ℚ) := by exact_mod_cast h2
  refine ⟨?_, ?_⟩
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hb_q]
    linarith
  · exact (div_le_iff₀ hb_q).mpr h1q

lemma blockStateFixed_bounds (m : ℕ) (hm : m ≠ 0) (bSize B k : ℕ) (sgn : ℤ) (term : ℕ) (hterm : term ≠ 0) (acc : ℤ) :
    let res := blockStateFixed (m ^ 2) bSize B k sgn term acc
    let exactSum : ℚ := ∑ j ∈ Finset.range (B * bSize),
      ((sgn : ℚ) * (-1 : ℚ) ^ j) / (((2 * (k + j) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ j))
    (acc : ℚ) / (FScale : ℚ) + exactSum - (B : ℚ) / (FScale : ℚ) ≤ (res.2.2.2 : ℚ) / (FScale : ℚ) ∧
    (res.2.2.2 : ℚ) / (FScale : ℚ) ≤ (acc : ℚ) / (FScale : ℚ) + exactSum := by
  induction B generalizing k sgn term acc with
  | zero =>
    simp [blockStateFixed]
  | succ B ih =>
    dsimp [blockStateFixed, oneBlockFixed]
    rcases smallLoop_spec m hm bSize k sgn term hterm 0 1 one_ne_zero with ⟨hk, hsgn, htm, htm_ne, hdn_ne, hsum⟩
    set r := smallLoop (m ^ 2) bSize k sgn term 0 1
    set delta : ℤ := (r.2.2.2.1 * (FScale : ℤ)) / (r.2.2.2.2 : ℤ)
    rcases ih r.1 r.2.1 r.2.2.1 htm_ne (acc + delta) with ⟨hlo, hhi⟩
    have h_fpos := FScale_pos
    have h_dn_pos : 0 < r.2.2.2.2 := Nat.pos_of_ne_zero hdn_ne
    rcases int_ediv_bounds (r.2.2.2.1 * (FScale : ℤ)) r.2.2.2.2 h_dn_pos with ⟨hd_lo, hd_hi⟩
    have h_blk : (r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) =
        ∑ j ∈ Finset.range bSize, ((sgn : ℚ) * (-1 : ℚ) ^ j) / (((2 * (k + j) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ j)) := by
      rw [hsum]; simp
    have h_delta_lo : (r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) - 1 / (FScale : ℚ) ≤ (delta : ℚ) / (FScale : ℚ) := by
      have h1 : ((r.2.2.2.1 * (FScale : ℤ) : ℤ) : ℚ) / (r.2.2.2.2 : ℚ) - 1 < (delta : ℚ) := hd_lo
      push_cast at h1
      rw [div_le_iff₀ h_fpos]
      calc ((r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) - 1 / (FScale : ℚ)) * (FScale : ℚ)
        _ = (r.2.2.2.1 : ℚ) * (FScale : ℚ) / (r.2.2.2.2 : ℚ) - 1 := by field_simp [ne_of_gt h_fpos]
        _ ≤ (delta : ℚ) := le_of_lt h1
    have h_delta_hi : (delta : ℚ) / (FScale : ℚ) ≤ (r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) := by
      have h1 : (delta : ℚ) ≤ ((r.2.2.2.1 * (FScale : ℤ) : ℤ) : ℚ) / (r.2.2.2.2 : ℚ) := hd_hi
      push_cast at h1
      rw [div_le_iff₀ h_fpos]
      calc (delta : ℚ) ≤ (r.2.2.2.1 : ℚ) * (FScale : ℚ) / (r.2.2.2.2 : ℚ) := h1
        _ = (r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) * (FScale : ℚ) := by ring
    have h_split : (B + 1) * bSize = bSize + B * bSize := by ring
    have h_sum_split :
        (∑ j ∈ Finset.range ((B + 1) * bSize),
          ((sgn : ℚ) * (-1 : ℚ) ^ j) / (((2 * (k + j) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ j))) =
        (∑ j ∈ Finset.range bSize,
          ((sgn : ℚ) * (-1 : ℚ) ^ j) / (((2 * (k + j) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ j))) +
        (∑ j ∈ Finset.range (B * bSize),
          (((r.2.1 : ℤ) : ℚ) * (-1 : ℚ) ^ j) / (((2 * (r.1 + j) + 1 : ℕ) : ℚ) * ((r.2.2.1 : ℚ) * ((m : ℚ) ^ 2) ^ j))) := by
      rw [h_split, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hk, hsgn, htm]
      have h_idx : k + (bSize + j) = k + bSize + j := by omega
      rw [h_idx, pow_add, pow_add]
      push_cast
      ring
    have h_acc_cast : ((acc + delta : ℤ) : ℚ) / (FScale : ℚ) = (acc : ℚ) / (FScale : ℚ) + (delta : ℚ) / (FScale : ℚ) := by
      push_cast; ring
    have h_B_cast : ((B + 1 : ℕ) : ℚ) / (FScale : ℚ) = (B : ℚ) / (FScale : ℚ) + 1 / (FScale : ℚ) := by
      push_cast; ring
    refine ⟨?_, ?_⟩
    · calc (acc : ℚ) / (FScale : ℚ) +
          (∑ j ∈ Finset.range ((B + 1) * bSize),
            ((sgn : ℚ) * (-1 : ℚ) ^ j) / (((2 * (k + j) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ j))) -
          ((B + 1 : ℕ) : ℚ) / (FScale : ℚ)
        _ = (acc : ℚ) / (FScale : ℚ) + ((r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) - 1 / (FScale : ℚ)) +
            (∑ j ∈ Finset.range (B * bSize),
              (((r.2.1 : ℤ) : ℚ) * (-1 : ℚ) ^ j) / (((2 * (r.1 + j) + 1 : ℕ) : ℚ) * ((r.2.2.1 : ℚ) * ((m : ℚ) ^ 2) ^ j))) -
            (B : ℚ) / (FScale : ℚ) := by rw [h_sum_split, h_blk, h_B_cast]; ring
        _ ≤ ((acc + delta : ℤ) : ℚ) / (FScale : ℚ) +
            (∑ j ∈ Finset.range (B * bSize),
              (((r.2.1 : ℤ) : ℚ) * (-1 : ℚ) ^ j) / (((2 * (r.1 + j) + 1 : ℕ) : ℚ) * ((r.2.2.1 : ℚ) * ((m : ℚ) ^ 2) ^ j))) -
            (B : ℚ) / (FScale : ℚ) := by linarith
        _ ≤ ((blockStateFixed (m ^ 2) bSize B r.1 r.2.1 r.2.2.1 (acc + delta)).2.2.2 : ℚ) / (FScale : ℚ) := hlo
    · calc ((blockStateFixed (m ^ 2) bSize B r.1 r.2.1 r.2.2.1 (acc + delta)).2.2.2 : ℚ) / (FScale : ℚ)
        _ ≤ ((acc + delta : ℤ) : ℚ) / (FScale : ℚ) +
            (∑ j ∈ Finset.range (B * bSize),
              (((r.2.1 : ℤ) : ℚ) * (-1 : ℚ) ^ j) / (((2 * (r.1 + j) + 1 : ℕ) : ℚ) * ((r.2.2.1 : ℚ) * ((m : ℚ) ^ 2) ^ j))) := hhi
        _ ≤ (acc : ℚ) / (FScale : ℚ) + (r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) +
            (∑ j ∈ Finset.range (B * bSize),
              (((r.2.1 : ℤ) : ℚ) * (-1 : ℚ) ^ j) / (((2 * (r.1 + j) + 1 : ℕ) : ℚ) * ((r.2.2.1 : ℚ) * ((m : ℚ) ^ 2) ^ j))) := by linarith
        _ = (acc : ℚ) / (FScale : ℚ) +
            (∑ j ∈ Finset.range ((B + 1) * bSize),
              ((sgn : ℚ) * (-1 : ℚ) ^ j) / (((2 * (k + j) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ j))) := by
          rw [h_sum_split, h_blk]; ring

lemma arctanInvPartialSum_fixed_bounds (m bSize B : ℕ) (hm : m ≠ 0) :
    let res := (blockTreeFixed (m ^ 2) bSize 10 B 0 1 m 0).2.2.2
    arctanInvPartialSum m (B * bSize) - (B : ℚ) / (FScale : ℚ) ≤ (res : ℚ) / (FScale : ℚ) ∧
    (res : ℚ) / (FScale : ℚ) ≤ arctanInvPartialSum m (B * bSize) := by
  dsimp only
  rw [blockTreeFixed_eq_blockStateFixed]
  rcases blockStateFixed_bounds m hm bSize B 0 1 m hm 0 with ⟨hlo, hhi⟩
  simp only [Int.cast_zero, zero_div, zero_add, Nat.zero_add, Int.cast_one, one_mul] at hlo hhi
  have hsum_eq :
      (∑ x ∈ Finset.range (B * bSize),
        (-1 : ℚ) ^ x / (((2 * x + 1 : ℕ) : ℚ) * ((m : ℚ) * ((m : ℚ) ^ 2) ^ x))) =
      arctanInvPartialSum m (B * bSize) := by
    dsimp [arctanInvPartialSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_pow : (m : ℚ) ^ (2 * j + 1) = (m : ℚ) * ((m : ℚ) ^ 2) ^ j := by
      rw [pow_add, pow_one, pow_mul]
      ring
    rw [h_pow]
  rw [hsum_eq] at hlo hhi
  exact ⟨hlo, hhi⟩
/-- Festkomma-Zähler (10^10050-skaliert) für untere und obere Machin-Schranke -/
def piLowerFixedInt : ℤ :=
  let a5 := (blockTreeFixed 25 10 10 720 0 1 5 0).2.2.2
  let a239 := (blockTreeFixed 57121 15 10 141 0 1 239 0).2.2.2
  16 * a5 - 4 * a239 - 12000

def piUpperFixedInt : ℤ :=
  let a5 := (blockTreeFixed 25 11 10 657 0 1 5 0).2.2.2
  let a239 := (blockTreeFixed 57121 10 10 210 0 1 239 0).2.2.2
  16 * a5 - 4 * a239 + 1000

lemma piLowerFixed_le_machin :
    (piLowerFixedInt : ℚ) / (FScale : ℚ) ≤ piLowerMachin 3600 1057 := by
  have h5 := arctanInvPartialSum_fixed_bounds 5 10 720 (by decide)
  have h239 := arctanInvPartialSum_fixed_bounds 239 15 141 (by decide)
  dsimp [piLowerFixedInt, piLowerMachin, arctanInvLower, arctanInvUpper]
  have h5_eq : 720 * 10 = 2 * 3600 := by decide
  have h239_eq : 141 * 15 = 2 * 1057 + 1 := by decide
  rw [h5_eq] at h5
  rw [h239_eq] at h239
  have h_fpos := FScale_pos
  push_cast
  have h_split :
      (16 * ((blockTreeFixed 25 10 10 720 0 1 5 0).2.2.2 : ℚ) -
       4 * ((blockTreeFixed 57121 15 10 141 0 1 239 0).2.2.2 : ℚ) - 12000) / (FScale : ℚ) =
      16 * (((blockTreeFixed 25 10 10 720 0 1 5 0).2.2.2 : ℚ) / (FScale : ℚ)) -
      4 * (((blockTreeFixed 57121 15 10 141 0 1 239 0).2.2.2 : ℚ) / (FScale : ℚ)) -
      12000 / (FScale : ℚ) := by ring
  rw [h_split]
  have h5_hi : ((blockTreeFixed 25 10 10 720 0 1 5 0).2.2.2 : ℚ) / (FScale : ℚ) ≤
      arctanInvPartialSum 5 (2 * 3600) := h5.2
  have h239_lo : arctanInvPartialSum 239 (2 * 1057 + 1) - (141 : ℚ) / (FScale : ℚ) ≤
      ((blockTreeFixed 57121 15 10 141 0 1 239 0).2.2.2 : ℚ) / (FScale : ℚ) := h239.1
  linarith

lemma machin_le_piUpperFixed :
    piUpperMachin 3613 1050 ≤ (piUpperFixedInt : ℚ) / (FScale : ℚ) := by
  have h5 := arctanInvPartialSum_fixed_bounds 5 11 657 (by decide)
  have h239 := arctanInvPartialSum_fixed_bounds 239 10 210 (by decide)
  dsimp [piUpperFixedInt, piUpperMachin, arctanInvLower, arctanInvUpper]
  have h5_eq : 657 * 11 = 2 * 3613 + 1 := by decide
  have h239_eq : 210 * 10 = 2 * 1050 := by decide
  rw [h5_eq] at h5
  rw [h239_eq] at h239
  have h_fpos := FScale_pos
  push_cast
  have h_split :
      (16 * ((blockTreeFixed 25 11 10 657 0 1 5 0).2.2.2 : ℚ) -
       4 * ((blockTreeFixed 57121 10 10 210 0 1 239 0).2.2.2 : ℚ) + 1000) / (FScale : ℚ) =
      16 * (((blockTreeFixed 25 11 10 657 0 1 5 0).2.2.2 : ℚ) / (FScale : ℚ)) -
      4 * (((blockTreeFixed 57121 10 10 210 0 1 239 0).2.2.2 : ℚ) / (FScale : ℚ)) +
      1000 / (FScale : ℚ) := by ring
  rw [h_split]
  have h5_lo : arctanInvPartialSum 5 (2 * 3613 + 1) - (657 : ℚ) / (FScale : ℚ) ≤
      ((blockTreeFixed 25 11 10 657 0 1 5 0).2.2.2 : ℚ) / (FScale : ℚ) := h5.1
  have h239_hi : ((blockTreeFixed 57121 10 10 210 0 1 239 0).2.2.2 : ℚ) / (FScale : ℚ) ≤
      arctanInvPartialSum 239 (2 * 1050) := h239.2
  linarith

/-- Zerlegt den 20.070-stelligen Integer-Vergleich in maximal 1.000-stellige Schritte (0 Stack-Überlauf!) -/
def ltChunked (a b : ℤ) : ℕ → Bool
  | 0 => decide (a < b)
  | n + 1 =>
      let B : ℤ := (fastPow10 1000 : ℤ)
      let qa := a / B
      let qb := b / B
      if qa < qb then true
      else if qb < qa then false
      else ltChunked (a % B) (b % B) n

lemma ltChunked_sound (a b : ℤ) (n : ℕ) (h : ltChunked a b n = true) : a < b := by
  induction n generalizing a b with
  | zero =>
    dsimp [ltChunked] at h
    exact of_decide_eq_true h
  | succ n ih =>
    dsimp [ltChunked] at h
    set B : ℤ := (fastPow10 1000 : ℤ)
    have hB : 0 < B := by
      dsimp [B]
      have : 0 < fastPow10 1000 := by
        rw [fastPow10Aux_eq 15 1000 (by decide)]
        positivity
      exact Int.ofNat_lt.mpr this
    split_ifs at h with h1 h2
    · have ha : a < (a / B + 1) * B := by
        have := Int.emod_lt_of_pos a hB
        have := Int.ediv_add_emod a B
        linarith
      have hb : (b / B) * B ≤ b := Int.ediv_mul_le b (ne_of_gt hB)
      have hq : (a / B + 1) * B ≤ (b / B) * B :=
        Int.mul_le_mul_of_nonneg_right (by omega) (le_of_lt hB)
      linarith
    · exact False.elim (Bool.false_ne_true h)
    · have hq : a / B = b / B := by omega
      have hrem : a % B < b % B := ih (a % B) (b % B) h
      have ha := Int.ediv_add_emod a B
      have hb := Int.ediv_add_emod b B
      rw [hq] at ha
      linarith

theorem check_int_lower :
    (pi_lo_num_val : ℤ) * (FScale : ℤ) < piLowerFixedInt * ((fastPow10 10020 : ℕ) : ℤ) :=
  ltChunked_sound _ _ 22 (by decide)

theorem check_int_upper :
    piUpperFixedInt * ((fastPow10 10020 : ℕ) : ℤ) < (pi_hi_num_val : ℤ) * (FScale : ℤ) :=
  ltChunked_sound _ _ 22 (by decide)

theorem machin_unterhalb_pi_lower :
    meinZertifikat.pi_lower < piLowerMachin 3600 1057 := by
  have h_sc : (0 : ℚ) < (scale_pi_val : ℚ) := by
    dsimp [scale_pi_val]; positivity
  have h_fp := FScale_pos
  have h1 : meinZertifikat.pi_lower < (piLowerFixedInt : ℚ) / (FScale : ℚ) := by
    dsimp [meinZertifikat, QuadraturZertifikat.pi_lower]
    rw [div_lt_div_iff₀ h_sc h_fp]
    have h_sc_eq : (scale_pi_val : ℤ) = ((fastPow10 10020 : ℕ) : ℤ) := by
      dsimp [scale_pi_val]
      rw [fastPow10_eq_10020]
    have h_int : (pi_lo_num_val : ℤ) * (FScale : ℤ) < piLowerFixedInt * (scale_pi_val : ℤ) := by
      rw [h_sc_eq]
      exact check_int_lower
    exact_mod_cast h_int
  exact lt_of_lt_of_le h1 piLowerFixed_le_machin

theorem machin_oberhalb_pi_upper :
    piUpperMachin 3613 1050 < meinZertifikat.pi_upper := by
  have h_sc : (0 : ℚ) < (scale_pi_val : ℚ) := by
    dsimp [scale_pi_val]; positivity
  have h_fp := FScale_pos
  have h1 : (piUpperFixedInt : ℚ) / (FScale : ℚ) < meinZertifikat.pi_upper := by
    dsimp [meinZertifikat, QuadraturZertifikat.pi_upper]
    rw [div_lt_div_iff₀ h_fp h_sc]
    have h_sc_eq : (scale_pi_val : ℤ) = ((fastPow10 10020 : ℕ) : ℤ) := by
      dsimp [scale_pi_val]
      rw [fastPow10_eq_10020]
    have h_int : piUpperFixedInt * (scale_pi_val : ℤ) < (pi_hi_num_val : ℤ) * (FScale : ℤ) := by
      rw [h_sc_eq]
      exact check_int_upper
    exact_mod_cast h_int
  exact lt_of_le_of_lt machin_le_piUpperFixed h1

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



