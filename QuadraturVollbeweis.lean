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
      rw [ih (e / 2) hlt, ← pow_add, ← pow_succ']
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
    r.1 = k + n ∧ r.2.1 = sgn * (-1) ^ n ∧ r.2.2.1 = term * (m ^ 2) ^ n ∧
    r.2.2.1 ≠ 0 ∧ r.2.2.2.2 ≠ 0 ∧
    (r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) = (num : ℚ) / (den : ℚ) +
      ∑ j ∈ Finset.range n, ((sgn : ℚ) * (-1 : ℚ) ^ j) /
        (((2 * (k + j) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ j)) := by
  induction n generalizing k sgn term num den with
  | zero => simp [smallLoop, hterm, hden]
  | succ n ih =>
    dsimp [smallLoop]
    set b : ℕ := (2 * k + 1) * term
    have hb : b ≠ 0 := Nat.mul_ne_zero (by omega) hterm
    set num' : ℤ := num * (b : ℤ) + sgn * (den : ℤ)
    set den' : ℕ := den * b
    rcases ih (k + 1) (-sgn) (term * m ^ 2) (Nat.mul_ne_zero hterm (pow_ne_zero 2 hm))
      num' den' (Nat.mul_ne_zero hden hb) with ⟨hk, hs, ht, htn, hdn, hsum⟩
    refine ⟨by omega, ?_, ?_, htn, hdn, ?_⟩
    · rw [hs, pow_succ]; ring
    · rw [ht, pow_succ]; ring
    · rw [hsum, Finset.sum_range_succ']
      have h0 : (num' : ℚ) / (den' : ℚ) =
          (num : ℚ) / (den : ℚ) + ((sgn : ℚ) * (-1 : ℚ) ^ 0) /
          (((2 * (k + 0) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ 0)) := by
        simp only [num', den', b, Nat.add_zero, pow_zero, mul_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        have hden_q : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden
        have hmul_q : ((2 * k + 1 : ℕ) : ℚ) * (term : ℚ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr hterm)
        have hc : (num : ℚ) * (((2 * k + 1 : ℕ) : ℚ) * (term : ℚ)) + (sgn : ℚ) * (den : ℚ) =
            (num : ℚ) * (((2 * k + 1 : ℕ) : ℚ) * (term : ℚ)) + (den : ℚ) * (sgn : ℚ) := by ring
        rw [div_add_div _ _ hden_q hmul_q, hc]
      rw [h0]
      have hshift :
          (∑ j ∈ Finset.range n,
            ((-sgn : ℤ) : ℚ) * (-1 : ℚ) ^ j /
              (((2 * (k + 1 + j) + 1 : ℕ) : ℚ) *
                (((term * m ^ 2 : ℕ) : ℚ) * ((m : ℚ) ^ 2) ^ j))) =
          (∑ j ∈ Finset.range n,
            (sgn : ℚ) * (-1 : ℚ) ^ (j + 1) /
              (((2 * (k + (j + 1)) + 1 : ℕ) : ℚ) *
                ((term : ℚ) * ((m : ℚ) ^ 2) ^ (j + 1)))) := by
        apply Finset.sum_congr rfl
        intro j _
        have hidx : k + (j + 1) = k + 1 + j := by omega
        rw [hidx, pow_succ]
        push_cast
        ring
      rw [hshift]
      ring

lemma int_ediv_bounds (a : ℤ) (b : ℕ) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) - 1 < ((a / (b : ℤ) : ℤ) : ℚ) ∧ ((a / (b : ℤ) : ℤ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  have hbz : (0 : ℤ) < (b : ℤ) := Int.ofNat_lt.mpr hb
  have hbq : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have h1q : (((a / (b : ℤ) : ℤ) : ℚ)) * (b : ℚ) ≤ (a : ℚ) := by
    exact_mod_cast Int.ediv_mul_le a (ne_of_gt hbz)
  have h2q : (a : ℚ) < (((a / (b : ℤ) : ℤ) : ℚ) + 1) * (b : ℚ) := by
    have h2 : a < (a / (b : ℤ) + 1) * (b : ℤ) := by
      linarith [Int.emod_lt_of_pos a hbz, Int.ediv_add_emod a (b : ℤ)]
    exact_mod_cast h2
  refine ⟨?_, ?_⟩
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hbq]; linarith
  · exact (le_div_iff₀ hbq).mpr h1q

lemma blockStateFixed_bounds (m : ℕ) (hm : m ≠ 0) (bSize B k : ℕ) (sgn : ℤ) (term : ℕ) (hterm : term ≠ 0) (acc : ℤ) :
    let res := blockStateFixed (m ^ 2) bSize B k sgn term acc
    let exactSum : ℚ := ∑ j ∈ Finset.range (B * bSize),
      ((sgn : ℚ) * (-1 : ℚ) ^ j) / (((2 * (k + j) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ j))
    (acc : ℚ) / (FScale : ℚ) + exactSum - (B : ℚ) / (FScale : ℚ) ≤ (res.2.2.2 : ℚ) / (FScale : ℚ) ∧
    (res.2.2.2 : ℚ) / (FScale : ℚ) ≤ (acc : ℚ) / (FScale : ℚ) + exactSum := by
  induction B generalizing k sgn term acc with
  | zero => simp [blockStateFixed]
  | succ B ih =>
    dsimp [blockStateFixed, oneBlockFixed]
    rcases smallLoop_spec m hm bSize k sgn term hterm 0 1 one_ne_zero with ⟨hk, hsgn, htm, htm_ne, hdn_ne, hsum⟩
    set r := smallLoop (m ^ 2) bSize k sgn term 0 1
    set delta : ℤ := (r.2.2.2.1 * (FScale : ℤ)) / (r.2.2.2.2 : ℤ)
    rcases ih r.1 r.2.1 r.2.2.1 htm_ne (acc + delta) with ⟨hlo, hhi⟩
    rcases int_ediv_bounds (r.2.2.2.1 * (FScale : ℤ)) r.2.2.2.2 (Nat.pos_of_ne_zero hdn_ne) with ⟨hd_lo, hd_hi⟩
    have hfp := FScale_pos
    have hblk : (r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) =
        ∑ j ∈ Finset.range bSize, ((sgn : ℚ) * (-1 : ℚ) ^ j) / (((2 * (k + j) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ j)) := by
      rw [hsum]; simp
    have hdlo : (r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) - 1 / (FScale : ℚ) ≤ (delta : ℚ) / (FScale : ℚ) := by
      have h1 : ((r.2.2.2.1 * (FScale : ℤ) : ℤ) : ℚ) / (r.2.2.2.2 : ℚ) - 1 < (delta : ℚ) := hd_lo
      push_cast at h1
      have h2 : ((r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) - 1 / (FScale : ℚ)) * (FScale : ℚ) ≤ (delta : ℚ) := by
        calc ((r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) - 1 / (FScale : ℚ)) * (FScale : ℚ)
          _ = (r.2.2.2.1 : ℚ) * (FScale : ℚ) / (r.2.2.2.2 : ℚ) - 1 := by field_simp [ne_of_gt hfp]; ring
          _ ≤ (delta : ℚ) := le_of_lt h1
      exact (le_div_iff₀ hfp).mpr h2
    have hdhi : (delta : ℚ) / (FScale : ℚ) ≤ (r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) := by
      have h1 : (delta : ℚ) ≤ ((r.2.2.2.1 * (FScale : ℤ) : ℤ) : ℚ) / (r.2.2.2.2 : ℚ) := hd_hi
      push_cast at h1
      have h2 : (delta : ℚ) ≤ ((r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ)) * (FScale : ℚ) := by
        linarith [show (r.2.2.2.1 : ℚ) * (FScale : ℚ) / (r.2.2.2.2 : ℚ) = ((r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ)) * (FScale : ℚ) by ring]
      exact (div_le_iff₀ hfp).mpr h2
    have hsplit : (∑ j ∈ Finset.range ((B + 1) * bSize),
          ((sgn : ℚ) * (-1 : ℚ) ^ j) / (((2 * (k + j) + 1 : ℕ) : ℚ) * ((term : ℚ) * ((m : ℚ) ^ 2) ^ j))) =
        (r.2.2.2.1 : ℚ) / (r.2.2.2.2 : ℚ) + ∑ j ∈ Finset.range (B * bSize),
          (((r.2.1 : ℤ) : ℚ) * (-1 : ℚ) ^ j) / (((2 * (r.1 + j) + 1 : ℕ) : ℚ) * ((r.2.2.1 : ℚ) * ((m : ℚ) ^ 2) ^ j)) := by
      rw [show (B + 1) * bSize = bSize + B * bSize by ring, Finset.sum_range_add, hblk]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hk, hsgn, htm, show k + (bSize + j) = k + bSize + j by omega, pow_add, pow_add]; push_cast; ring
    have hacc : ((acc + delta : ℤ) : ℚ) / (FScale : ℚ) = (acc : ℚ) / (FScale : ℚ) + (delta : ℚ) / (FScale : ℚ) := by push_cast; ring
    have hBc : ((B + 1 : ℕ) : ℚ) / (FScale : ℚ) = (B : ℚ) / (FScale : ℚ) + 1 / (FScale : ℚ) := by push_cast; ring
    rw [hsplit, hBc]; rw [hacc] at hlo hhi
    exact ⟨by linarith, by linarith⟩

lemma arctanInvPartialSum_fixed_bounds (m bSize B : ℕ) (hm : m ≠ 0) :
    let res := (blockTreeFixed (m ^ 2) bSize 10 B 0 1 m 0).2.2.2
    arctanInvPartialSum m (B * bSize) - (B : ℚ) / (FScale : ℚ) ≤ (res : ℚ) / (FScale : ℚ) ∧
    (res : ℚ) / (FScale : ℚ) ≤ arctanInvPartialSum m (B * bSize) := by
  dsimp only; rw [blockTreeFixed_eq_blockStateFixed]
  rcases blockStateFixed_bounds m hm bSize B 0 1 m hm 0 with ⟨hlo, hhi⟩
  simp only [Int.cast_zero, zero_div, zero_add, Nat.zero_add, Int.cast_one, one_mul] at hlo hhi
  have hsum : (∑ x ∈ Finset.range (B * bSize), (-1 : ℚ) ^ x / (((2 * x + 1 : ℕ) : ℚ) * ((m : ℚ) * ((m : ℚ) ^ 2) ^ x))) =
      arctanInvPartialSum m (B * bSize) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (m : ℚ) ^ (2 * j + 1) = (m : ℚ) * ((m : ℚ) ^ 2) ^ j by rw [pow_add, pow_one, pow_mul]; ring]
  rw [hsum] at hlo hhi
  exact ⟨hlo, hhi⟩
def piLowerFixedInt : ℤ :=
  16 * (blockTreeFixed 25 10 10 720 0 1 5 0).2.2.2 - 4 * (blockTreeFixed 57121 15 10 141 0 1 239 0).2.2.2 - 12000

def piUpperFixedInt : ℤ :=
  16 * (blockTreeFixed 25 11 10 657 0 1 5 0).2.2.2 - 4 * (blockTreeFixed 57121 4 10 529 0 1 239 0).2.2.2 + 12000

lemma piLowerFixed_le_machin : (piLowerFixedInt : ℚ) / (FScale : ℚ) ≤ piLowerMachin 3600 1057 := by
  have h5 := arctanInvPartialSum_fixed_bounds 5 10 720 (by decide)
  have h239 := arctanInvPartialSum_fixed_bounds 239 15 141 (by decide)
  dsimp only at h5 h239
  norm_num only [Nat.reducePow, Nat.reduceMul] at h5 h239
  have hpos : (0 : ℚ) < 1 / (FScale : ℚ) := div_pos zero_lt_one FScale_pos
  dsimp [piLowerFixedInt, piLowerMachin, arctanInvLower, arctanInvUpper]
  push_cast
  have hs : (16 * ((blockTreeFixed 25 10 10 720 0 1 5 0).2.2.2 : ℚ) -
      4 * ((blockTreeFixed 57121 15 10 141 0 1 239 0).2.2.2 : ℚ) - 12000) / (FScale : ℚ) =
      16 * (((blockTreeFixed 25 10 10 720 0 1 5 0).2.2.2 : ℚ) / (FScale : ℚ)) -
      4 * (((blockTreeFixed 57121 15 10 141 0 1 239 0).2.2.2 : ℚ) / (FScale : ℚ)) - 12000 * (1 / (FScale : ℚ)) := by ring
  have h239_lo : arctanInvPartialSum 239 2115 - 141 * (1 / (FScale : ℚ)) ≤
      ((blockTreeFixed 57121 15 10 141 0 1 239 0).2.2.2 : ℚ) / (FScale : ℚ) := by
    linarith [h239.1, show (141 : ℚ) / (FScale : ℚ) = 141 * (1 / (FScale : ℚ)) by ring]
  rw [hs]; linarith [h5.2, h239_lo]

lemma machin_le_piUpperFixed : piUpperMachin 3613 1058 ≤ (piUpperFixedInt : ℚ) / (FScale : ℚ) := by
  have h5 := arctanInvPartialSum_fixed_bounds 5 11 657 (by decide)
  have h239 := arctanInvPartialSum_fixed_bounds 239 4 529 (by decide)
  dsimp only at h5 h239
  norm_num only [Nat.reducePow, Nat.reduceMul] at h5 h239
  have hpos : (0 : ℚ) < 1 / (FScale : ℚ) := div_pos zero_lt_one FScale_pos
  dsimp [piUpperFixedInt, piUpperMachin, arctanInvLower, arctanInvUpper]
  push_cast
  have hs : (16 * ((blockTreeFixed 25 11 10 657 0 1 5 0).2.2.2 : ℚ) -
      4 * ((blockTreeFixed 57121 4 10 529 0 1 239 0).2.2.2 : ℚ) + 12000) / (FScale : ℚ) =
      16 * (((blockTreeFixed 25 11 10 657 0 1 5 0).2.2.2 : ℚ) / (FScale : ℚ)) -
      4 * (((blockTreeFixed 57121 4 10 529 0 1 239 0).2.2.2 : ℚ) / (FScale : ℚ)) + 12000 * (1 / (FScale : ℚ)) := by ring
  have h5_lo : arctanInvPartialSum 5 7227 - 657 * (1 / (FScale : ℚ)) ≤
      ((blockTreeFixed 25 11 10 657 0 1 5 0).2.2.2 : ℚ) / (FScale : ℚ) := by
    linarith [h5.1, show (657 : ℚ) / (FScale : ℚ) = 657 * (1 / (FScale : ℚ)) by ring]
  rw [hs]; linarith [h5_lo, h239.2]

theorem check_int_lower_10020 : (pi_lo_num_val : ℤ) < piLowerFixedInt / ((10 ^ 30 : ℕ) : ℤ) := by decide
theorem check_int_upper_10020 : piUpperFixedInt / ((10 ^ 30 : ℕ) : ℤ) + 1 ≤ (pi_hi_num_val : ℤ) := by decide

lemma fscale_eq_scale_mul : (FScale : ℤ) = (scale_pi_val : ℤ) * ((10 ^ 30 : ℕ) : ℤ) := by
  have h : FScale = scale_pi_val * 10 ^ 30 := by
    rw [FScale_eq_pow]; dsimp [scale_pi_val]
  exact_mod_cast h

theorem machin_unterhalb_pi_lower : meinZertifikat.pi_lower < piLowerMachin 3600 1057 := by
  have hd : (0 : ℤ) < ((10 ^ 30 : ℕ) : ℤ) := by positivity
  have hsc : (0 : ℤ) < scale_pi_val := by dsimp [scale_pi_val]; positivity
  have hmul := Int.mul_lt_mul_of_pos_right check_int_lower_10020 hd
  have hdiv := Int.ediv_mul_le piLowerFixedInt (ne_of_gt hd)
  have hint : (pi_lo_num_val : ℤ) * (FScale : ℤ) < piLowerFixedInt * (scale_pi_val : ℤ) := by
    rw [fscale_eq_scale_mul]; linarith [Int.mul_lt_mul_of_pos_right (lt_of_lt_of_le hmul hdiv) hsc]
  have h1 : meinZertifikat.pi_lower < (piLowerFixedInt : ℚ) / (FScale : ℚ) := by
    dsimp [meinZertifikat, QuadraturZertifikat.pi_lower]
    rw [div_lt_div_iff₀ (by exact_mod_cast hsc) FScale_pos]; exact_mod_cast hint
  exact lt_of_lt_of_le h1 piLowerFixed_le_machin

theorem machin_oberhalb_pi_upper : piUpperMachin 3613 1058 < meinZertifikat.pi_upper := by
  have hd : (0 : ℤ) < ((10 ^ 30 : ℕ) : ℤ) := by positivity
  have hsc : (0 : ℤ) < scale_pi_val := by dsimp [scale_pi_val]; positivity
  have hlt : piUpperFixedInt < (piUpperFixedInt / ((10 ^ 30 : ℕ) : ℤ) + 1) * ((10 ^ 30 : ℕ) : ℤ) := by
    linarith [Int.emod_lt_of_pos piUpperFixedInt hd, Int.ediv_add_emod piUpperFixedInt ((10 ^ 30 : ℕ) : ℤ)]
  have hmul := Int.mul_le_mul_of_nonneg_right check_int_upper_10020 (le_of_lt hd)
  have hint : piUpperFixedInt * (scale_pi_val : ℤ) < (pi_hi_num_val : ℤ) * (FScale : ℤ) := by
    rw [fscale_eq_scale_mul]; linarith [Int.mul_lt_mul_of_pos_right (lt_of_lt_of_le hlt hmul) hsc]
  have h1 : (piUpperFixedInt : ℚ) / (FScale : ℚ) < meinZertifikat.pi_upper := by
    dsimp [meinZertifikat, QuadraturZertifikat.pi_upper]
    rw [div_lt_div_iff₀ FScale_pos (by exact_mod_cast hsc)]; exact_mod_cast hint
  exact lt_of_le_of_lt machin_le_piUpperFixed h1

noncomputable def real_pi_ist_konstruktiv : KonstruktivesPi meinZertifikat where
  val := Real.pi
  h_lower := lt_trans (by exact_mod_cast machin_unterhalb_pi_lower) (pi_exact_interval_soundness 3600 1057).1
  h_upper := lt_trans (pi_exact_interval_soundness 3613 1058).2 (by exact_mod_cast machin_oberhalb_pi_upper)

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

#print axioms smallLoop_spec
#print axioms blockStateFixed_bounds
#print axioms piLowerFixed_le_machin
#print axioms machin_le_piUpperFixed
#print axioms check_int_lower_10020
#print axioms check_int_upper_10020
#print axioms real_pi_sicherheitskorridor_761
#print axioms real_pi_sicherheitskorridor_10000
#print axioms real_pi_archimedische_spirale_hoehensatz

end QuadraturVollbeweis
