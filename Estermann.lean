import Mathlib
import Mathlib.Tactic

/-!
# Estermann kernel (single-file integration)

Formalisation of the combinatorial and algebraic kernel of the paper
"Boxed divisor correlations and band structure of ternary additive divisor sums"
(submission draft). Each declaration carries the number of the corresponding
statement in the paper:

* Section 3:   Theorem 1 (Disjointness); band-size bounds (11a), (11b).
* Section 8:   Lemma P in the disjointness regime (sub-Poisson); Appendix A (A.1).
* Section 11:  Theorems 9-11 (spectral second moment, locking criterion,
               disjoint-region scalar bound); definitions (25)-(26).
* Appendix B:  Lemmas F, F' (bijective reindexing of F(q)); the sign-necessary
               error bound (B.2)-(B.3).

Two statements are registered as named open problems (axioms, not sorries),
in agreement with their "open" status in the paper: the deep-region estimate
(28) and the one-quarter law (B.4).
-/
open scoped BigOperators

noncomputable section

/-! ## Section 3 (Theorem 1): disjointness -/

namespace Estermann

 /--
Theorem 1 (Disjointness). If `2·H² < q`, two distinct coprime rows in
`[1,H]²` cannot represent the same residue modulo `q`; hence the
representation count `N_H(γ)` takes values in `{0,1}`.
-/
theorem disjointness {q p' q' p'' q'' H : ℕ}
    (hH : 2 * H * H < q)
    (hp' : 1 ≤ p') (hq' : 1 ≤ q') (hp'' : 1 ≤ p'') (hq'' : 1 ≤ q'')
    (hpp' : p' ≤ H) (hqq' : q' ≤ H) (hpp'' : p'' ≤ H) (hqq'' : q'' ≤ H)
    (hcop : Nat.gcd p' q' = 1)
    (hcop' : Nat.gcd p'' q'' = 1)
    (hcong : (q : ℤ) ∣ ((q' * p'') : ℤ) - ((q'' * p') : ℤ)) :
    p' = p'' ∧ q' = q'' := by
  let d : ℤ := (q' * p'') - (q'' * p')
  -- Step 1: `|d| ≤ 2·H²`  (triangle inequality on `natAbs`).
  have hd_mag : d.natAbs ≤ 2 * H * H := by
    calc
      d.natAbs ≤ ((q' * p'') : ℤ).natAbs + ((q'' * p') : ℤ).natAbs := by
        simpa [d] using Int.natAbs_sub_le ((q' * p'') : ℤ) ((q'' * p') : ℤ)
      _ = q' * p'' + q'' * p' := by simp [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ H * H + H * H := by
        exact Nat.add_le_add (Nat.mul_le_mul hqq' hpp'') (Nat.mul_le_mul hqq'' hpp')
      _ = 2 * (H * H) := by omega
      _ = 2 * H * H := by ring
  -- Step 2: `2·H² < q`  ⟹  `|d| < q`.
  have hd_lt : d.natAbs < q := by
    exact lt_of_le_of_lt hd_mag hH
  -- Step 3: `q | d` and `|d| < q`  ⟹  `d = 0`.
  have hd_zero : d = 0 := by
    by_contra hnz
    obtain ⟨k, hk⟩ := hcong
    have hd_eq : d = (q : ℤ) * k := by simpa [d] using hk
    have hk_ne : k ≠ 0 := by
      intro hk0
      apply hnz
      simpa [hd_eq, hk0, mul_zero]
    have hdabs_ge : q ≤ d.natAbs := by
      rw [hd_eq, Int.natAbs_mul]
      simp only [Int.natAbs_natCast]
      have hkpos : 1 ≤ k.natAbs := by omega
      have hqpos : 1 ≤ q := by omega
      nlinarith
    exact not_le_of_gt hd_lt hdabs_ge
  -- Step 4: `q'·p'' = q''·p'` (in `ℕ`), then cancel via coprimality.
  have hprod : q' * p'' = q'' * p' := by
    have hz : ((q' * p'') : ℤ) - ((q'' * p') : ℤ) = 0 := by
      simpa [d] using hd_zero
    exact Int.ofNat.inj (sub_eq_zero.mp hz)
  have hcp : Nat.Coprime p' q' := hcop
  have hcp' : Nat.Coprime p'' q'' := hcop'
  have hdv1 : p' ∣ q' * p'' := by
    rw [hprod]
    exact ⟨q'', by rw [mul_comm]⟩
  have hdv2 : p'' ∣ q'' * p' := by
    rw [← hprod]
    exact ⟨q', by rw [mul_comm]⟩
  have hpp : p' ∣ p'' := Nat.Coprime.dvd_of_dvd_mul_left hcp hdv1
  have hpp' : p'' ∣ p' := Nat.Coprime.dvd_of_dvd_mul_left hcp' hdv2
  have heq_pp : p' = p'' := Nat.dvd_antisymm hpp hpp'
  have heq_qq : q' = q'' := by
    have hprod_pp : q' * p' = q'' * p' := by simpa [heq_pp.symm] using hprod
    have hm : p' * q' = p' * q'' := by
      calc
        p' * q' = q' * p' := by rw [mul_comm]
        _ = q'' * p' := hprod_pp
        _ = p' * q'' := by rw [mul_comm]
    exact Nat.mul_left_cancel (by omega) hm
  exact ⟨heq_pp, heq_qq⟩

/-! ## Section 8: Lemma P (sub-Poisson) in the disjointness regime -/

/-- A natural number `n ≤ 1` satisfies `n² = n` (`0²=0`, `1²=1`). -/
lemma sq_eq_self_of_le_one (n : ℕ) (hn : n ≤ 1) : n ^ 2 = n := by
  interval_cases n <;> norm_num

/-- The same identity after casting to `ℝ`. -/
lemma real_sq_eq_self_of_nat_le_one (n : ℕ) (hn : n ≤ 1) :
    ((n : ℝ) ^ 2) = (n : ℝ) := by
  have hsq : n ^ 2 = n := sq_eq_self_of_le_one n hn
  exact_mod_cast hsq

 /--
Lemma P (disjointness regime). A `{0,1}`-valued count is automatically
sub-Poisson: the mass-weighted second moment equals the first moment and
`Var ≤ E₁` holds for any weight. This is the assumption-free kernel of
Lemma P in the regime `H ≤ √(q/2)`.
-/
theorem lemmaP_subPoisson_unconditional {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → ℝ) (N : α → ℕ)
    (hN : ∀ i, N i ≤ 1) :
    (∑ i, A i * ((N i : ℝ) ^ 2)) = (∑ i, A i * (N i : ℝ))
      ∧ (∑ i, A i * (N i : ℝ)) - (∑ i, A i * (N i : ℝ)) ^ 2
            ≤ (∑ i, A i * (N i : ℝ)) := by
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    have he := real_sq_eq_self_of_nat_le_one (N i) (hN i)
    rw [he]
  · have hsq : 0 ≤ (∑ i, A i * (N i : ℝ)) ^ 2 := sq_nonneg _
    nlinarith

 /--
The `{0,1}`-valued count is sub-Poisson: `Var = E₁ − E₁² ≤ E₁`
(Appendix A, disjoint-region instance of Conjecture P).
-/
theorem subPoisson_variance_realized {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → ℝ) (N : α → ℕ)
    (hN : ∀ i, N i ≤ 1) :
    (∑ i, A i * (N i : ℝ)) - (∑ i, A i * (N i : ℝ)) ^ 2
      ≤ (∑ i, A i * (N i : ℝ)) := by
  have hsq : 0 ≤ (∑ i, A i * (N i : ℝ)) ^ 2 := sq_nonneg _
  nlinarith

/-! ## Section 3: band-size bound (11) -/

/-- `φ(h)` as a finite set: integers `m ∈ [1,h]` coprime to `h`. -/
noncomputable def phiSet (h : ℕ) : Finset ℕ :=
  (Finset.Icc 1 h).filter fun m : ℕ => Nat.gcd m h = 1

/-- The Euler-totient-style count `φ(h) = #(phiSet h)`. -/
noncomputable def phi₀ (h : ℕ) : ℕ :=
  (phiSet h).card

/-- The `p = h` fibre `{h} × φSet`. -/
noncomputable def leftFibre (h : ℕ) : Finset (ℕ × ℕ) :=
  ({h} : Finset ℕ) ×ˢ phiSet h

/-- The `q = h` fibre `φSet × {h}`. -/
noncomputable def rightFibre (h : ℕ) : Finset (ℕ × ℕ) :=
  phiSet h ×ˢ ({h} : Finset ℕ)

/-- The ordered coprime pairs of height exactly `h`. -/
noncomputable def bandPairs (h : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 h) ×ˢ (Finset.Icc 1 h)).filter fun pq : ℕ × ℕ =>
    Nat.gcd pq.1 pq.2 = 1 ∧ Nat.max pq.1 pq.2 = h

/-- The left fibre has cardinality `φ(h)` (product with a singleton). -/
theorem leftFibre_card (h : ℕ) : (leftFibre h).card = phi₀ h := by
  simp [leftFibre, phi₀, Finset.card_product]

/-- The right fibre has cardinality `φ(h)` (product with a singleton). -/
theorem rightFibre_card (h : ℕ) : (rightFibre h).card = phi₀ h := by
  simp [rightFibre, phi₀, Finset.card_product]

/-- If `p,q ≤ h` and `max(p,q) = h`, then `p = h` or `q = h`. -/
theorem max_eq_fst_or_snd {p q h : ℕ} (hp : p ≤ h) (hq : q ≤ h)
    (hmax : Nat.max p q = h) : p = h ∨ q = h := by
  by_cases hsplit : q ≤ p
  · left
    have hmpp : Nat.max p q = p := Nat.max_eq_left hsplit
    calc
      p = Nat.max p q := by rw [hmpp]
      _ = h := hmax
  · right
    have hpq : p ≤ q := le_of_not_ge hsplit
    have hmqq : Nat.max p q = q := Nat.max_eq_right hpq
    calc
      q = Nat.max p q := by rw [hmqq]
      _ = h := hmax

/-- `gcd(a,b)=1` implies `gcd(b,a)=1`. -/
theorem gcd_sym {a b : ℕ} (h : Nat.gcd a b = 1) : Nat.gcd b a = 1 := by
  simpa [Nat.gcd_comm] using h

/--
Every coprime pair of height `h` lies in a left or right fibre; hence the pair
count is at most `card(leftFibre) + card(rightFibre) = 2·φ(h)`.
-/
theorem bandPairs_le_two_phi (h : ℕ) : (bandPairs h).card ≤ 2 * phi₀ h := by
  let L : Finset (ℕ × ℕ) := (bandPairs h).filter fun pq : ℕ × ℕ => pq.1 = h
  let R : Finset (ℕ × ℕ) := (bandPairs h).filter fun pq : ℕ × ℕ => pq.2 = h
  -- L ⊆ leftFibre h
  have hLsub : L ⊆ leftFibre h := by
    intro pq hpq
    rcases pq with ⟨p, q⟩
    have hmemL : (p, q) ∈ (bandPairs h).filter (fun x : ℕ × ℕ => x.1 = h) := by
      simpa [L] using hpq
    have h1 := (Finset.mem_filter.mp hmemL)
    rcases h1 with ⟨hband, hfst⟩
    have h2 := (Finset.mem_filter.mp hband)
    rcases h2 with ⟨hprod, hpred⟩
    rcases hpred with ⟨hgcd, hmax⟩
    have hprod' : p ∈ Finset.Icc 1 h ∧ q ∈ Finset.Icc 1 h :=
      Finset.mem_product.mp hprod
    rw [leftFibre, Finset.mem_product]
    constructor
    · simp
      exact hfst
    · rw [phiSet, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · constructor
        · exact (Finset.mem_Icc.mp hprod'.2).1
        · exact (Finset.mem_Icc.mp hprod'.2).2
      · have hp_eq : p = h := by simpa using hfst
        have hgh : Nat.gcd h q = 1 := by simpa [hp_eq] using hgcd
        exact gcd_sym hgh
  -- R ⊆ rightFibre h
  have hRsub : R ⊆ rightFibre h := by
    intro pq hpq
    rcases pq with ⟨p, q⟩
    have hmemR : (p, q) ∈ (bandPairs h).filter (fun x : ℕ × ℕ => x.2 = h) := by
      simpa [R] using hpq
    have h1 := (Finset.mem_filter.mp hmemR)
    rcases h1 with ⟨hband, hsnd⟩
    have h2 := (Finset.mem_filter.mp hband)
    rcases h2 with ⟨hprod, hpred⟩
    rcases hpred with ⟨hgcd, hmax⟩
    have hprod' : p ∈ Finset.Icc 1 h ∧ q ∈ Finset.Icc 1 h :=
      Finset.mem_product.mp hprod
    rw [rightFibre, Finset.mem_product]
    constructor
    · rw [phiSet, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · constructor
        · exact (Finset.mem_Icc.mp hprod'.1).1
        · exact (Finset.mem_Icc.mp hprod'.1).2
      · have hq_eq : q = h := by simpa using hsnd
        have hgp : Nat.gcd p h = 1 := by simpa [hq_eq] using hgcd
        exact hgp
    · simp
      exact hsnd
  -- bandPairs h ⊆ L ∪ R
  have hcover : bandPairs h ⊆ L ∪ R := by
    intro pq hpq
    rcases pq with ⟨p, q⟩
    have h1 := (Finset.mem_filter.mp hpq)
    rcases h1 with ⟨hprod, hpred⟩
    rcases hpred with ⟨hgcd, hmax⟩
    have hprod' : p ∈ Finset.Icc 1 h ∧ q ∈ Finset.Icc 1 h :=
      Finset.mem_product.mp hprod
    have hp_le : p ≤ h := (Finset.mem_Icc.mp hprod'.1).2
    have hq_le : q ≤ h := (Finset.mem_Icc.mp hprod'.2).2
    rcases max_eq_fst_or_snd hp_le hq_le hmax with hp_or | hq_or
    · rw [Finset.mem_union]
      left
      change (p, q) ∈ (bandPairs h).filter (fun x : ℕ × ℕ => x.1 = h)
      rw [Finset.mem_filter]
      constructor
      · exact hpq
      · simpa [hp_or]
    · rw [Finset.mem_union]
      right
      change (p, q) ∈ (bandPairs h).filter (fun x : ℕ × ℕ => x.2 = h)
      rw [Finset.mem_filter]
      constructor
      · exact hpq
      · simpa [hq_or]
  -- assemble the cardinality bounds
  have hLc : L.card ≤ phi₀ h := by
    have hc : L.card ≤ (leftFibre h).card := Finset.card_le_card hLsub
    rwa [leftFibre_card] at hc
  have hRc : R.card ≤ phi₀ h := by
    have hc : R.card ≤ (rightFibre h).card := Finset.card_le_card hRsub
    rwa [rightFibre_card] at hc
  have hcov : (bandPairs h).card ≤ L.card + R.card := by
    have h1 : (bandPairs h).card ≤ (L ∪ R).card := Finset.card_le_card hcover
    exact le_trans h1 (Finset.card_union_le (s := L) (t := R))
  have hsum : L.card + R.card ≤ 2 * phi₀ h := by omega
  exact le_trans hcov hsum

/-! ## Section 3: the 4φ band bound (11b), via sign folding -/

 /-- The residues generated by the coprime pairs of height exactly `h`,
    with the sign fold: each pair contributes `b` and `-b`. -/
noncomputable def heightBandResidues (h : ℕ) : Finset ℤ :=
  (bandPairs h).image (fun ab : ℕ × ℕ => (ab.2 : ℤ))
    ∪ (bandPairs h).image (fun ab : ℕ × ℕ => - (ab.2 : ℤ))

/-- (11b), machine check: `heightBandResidues h` has at most
    `2·#(bandPairs h)` elements. -/
theorem heightBandResidues_card_le_twice (h : ℕ) :
    (heightBandResidues h).card ≤ 2 * (bandPairs h).card := by
  unfold heightBandResidues
  have h1 : ((bandPairs h).image (fun ab : ℕ × ℕ => (ab.2 : ℤ))).card ≤ (bandPairs h).card :=
    Finset.card_image_le
  have h2 : ((bandPairs h).image (fun ab : ℕ × ℕ => - (ab.2 : ℤ))).card ≤ (bandPairs h).card :=
    Finset.card_image_le
  exact le_trans (Finset.card_union_le (s := (bandPairs h).image (fun ab : ℕ × ℕ => (ab.2 : ℤ)))
    (t := (bandPairs h).image (fun ab : ℕ × ℕ => - (ab.2 : ℤ)))) (by omega)

/-- (11), machine check: `heightBandResidues h` has at most `4·φ(h)`
    elements, combining (11a) (`≤ 2φ(h)` pairs) with the two-fold sign
    folding. -/
theorem heightBandResidues_card_le_four_phi (h : ℕ) :
    (heightBandResidues h).card ≤ 4 * phi₀ h := by
  have h2 : (heightBandResidues h).card ≤ 2 * (bandPairs h).card :=
    heightBandResidues_card_le_twice h
  have hp : (bandPairs h).card ≤ 2 * phi₀ h := bandPairs_le_two_phi h
  have hsum : 2 * (bandPairs h).card ≤ 4 * phi₀ h := by nlinarith
  exact le_trans h2 hsum


/-- Theorem 11a (Extended trivial region), algebraic kernel: if `H² < q`,
    two coprime rows in `[1,H]²` that are congruent modulo `q` are equal.
    The determinant bound `|b·a' − a·b'| ≤ H² − 1` is sharper than the
    disjointness bound `2H² < q` of Theorem 1. -/
theorem disjointness_trivial {q a b a' b' H : ℕ}
    (hH : H * H < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : 1 ≤ a') (hb' : 1 ≤ b')
    (hle : a ≤ H ∧ b ≤ H ∧ a' ≤ H ∧ b' ≤ H)
    (hcop : Nat.gcd a b = 1) (hcop' : Nat.gcd a' b' = 1)
    (hcong : (q : ℤ) ∣ ((b * a' : ℕ) - (a * b' : ℕ) : ℤ)) :
    a = a' ∧ b = b' := by
  let d : ℤ := (b * a') - (a * b')
  -- Step 1: `|d| ≤ H²`  (both products lie in `[1, H²]`).
  have hd_mag : d.natAbs ≤ H * H := by
    by_cases hxy : (b * a' : ℤ) ≤ (a * b' : ℤ)
    · have hd_nonpos : d ≤ 0 := by
        unfold d
        omega
      have hd_abs : d.natAbs = (a * b' : ℕ) - (b * a' : ℕ) := by
        have hneg : -d = ((a * b') : ℤ) - ((b * a') : ℤ) := by
          unfold d
          omega
        rw [Int.natAbs_of_nonpos hd_nonpos, hneg]
        have hle' : (b * a' : ℕ) ≤ (a * b' : ℕ) := by
          exact_mod_cast hxy
        rw [Int.ofNat_sub hle']
        rfl
      rw [hd_abs]
      exact le_trans (Nat.sub_le _ _) (Nat.mul_le_mul hle.1 hle.2.2.2)
    · have hd_nonneg : 0 ≤ d := by
        unfold d
        omega
      have hd_abs : d.natAbs = (b * a' : ℕ) - (a * b' : ℕ) := by
        rw [Int.natAbs_of_nonneg hd_nonneg]
        have hle' : (a * b' : ℕ) ≤ (b * a' : ℕ) := by
          exact_mod_cast (le_of_not_ge hxy)
        rw [Int.ofNat_sub hle']
        rfl
      rw [hd_abs]
      exact le_trans (Nat.sub_le _ _) (Nat.mul_le_mul hle.2.1 hle.2.2.1)
  -- Step 2: `H² < q`  ⟹  `|d| < q`.
  have hd_lt : d.natAbs < q := by
    exact lt_of_le_of_lt hd_mag hH
  -- Step 3: `q | d` and `|d| < q`  ⟹  `d = 0`.
  have hd_zero : d = 0 := by
    by_contra hnz
    obtain ⟨k, hk⟩ := hcong
    have hd_eq : d = (q : ℤ) * k := by simpa [d] using hk
    have hk_ne : k ≠ 0 := by
      intro hk0
      apply hnz
      simpa [hd_eq, hk0, mul_zero]
    have hdabs_ge : q ≤ d.natAbs := by
      rw [hd_eq, Int.natAbs_mul]
      simp only [Int.natAbs_natCast]
      have hkpos : 1 ≤ k.natAbs := by omega
      have hqpos : 1 ≤ q := by omega
      nlinarith
    exact not_le_of_gt hd_lt hdabs_ge
  -- Step 4: `b·a' = a·b'`, then cancel via coprimality.
  have hprod : b * a' = a * b' := by
    have hz : ((b * a') : ℤ) - ((a * b') : ℤ) = 0 := by
      simpa [d] using hd_zero
    exact Int.ofNat.inj (sub_eq_zero.mp hz)
  have hcp : Nat.Coprime a b := hcop
  have hcp' : Nat.Coprime a' b' := hcop'
  have hdv1 : a ∣ b * a' := by
    rw [hprod]
    exact ⟨b', by rw [mul_comm]⟩
  have hdv2 : a' ∣ a * b' := by
    rw [← hprod]
    exact ⟨b, by rw [mul_comm]⟩
  have hpp : a ∣ a' := Nat.Coprime.dvd_of_dvd_mul_left hcp hdv1
  have hpp' : a' ∣ a := Nat.Coprime.dvd_of_dvd_mul_left hcp' hdv2
  have heq_aa : a = a' := Nat.dvd_antisymm hpp hpp'
  have heq_bb : b = b' := by
    have hpa' : a' ≠ 0 := by omega
    have hmain : b * a' = b' * a' := by
      calc
        b * a' = a * b' := hprod
        _ = b' * a := by rw [mul_comm]
        _ = b' * a' := by rw [heq_aa]
    exact Nat.mul_right_cancel hpa' hmain
  exact ⟨heq_aa, heq_bb⟩

end Estermann

/-! ## Section 11: the locking criterion -/

namespace EstermannSARGIN

/-! Notation: `n = Σ_γ N γ`, `S = Σ_γ N γ(N γ − 1)` (collision excess). -/

/-- The collision excess `S := Σ_γ N γ (N γ − 1)` (Section 11, (26)). -/
noncomputable def collisionExcess {ι : Type*} [Fintype ι] (N : ι → ℕ) : ℕ :=
  ∑ γ : ι, N γ * (N γ - 1)

/-- Pointwise identity `n² = n + n·(n−1)`. -/
lemma sq_eq_self_add_excess (n : ℕ) : n ^ 2 = n + n * (n - 1) := by
  by_cases h0 : n = 0
  · subst n; simp
  · have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
    calc
      n ^ 2 = n * n := by rw [pow_two]
      _ = n * (1 + (n - 1)) := by congr 1; omega
      _ = n + n * (n - 1) := by ring

/-- (Theorem 9) Spectral second moment: `Σ_γ (N γ)² = n + S`. -/
theorem excess_sum_identity {ι : Type*} [Fintype ι]
    (N : ι → ℕ) :
    (∑ γ : ι, (N γ) ^ 2) = (∑ γ : ι, N γ) + collisionExcess N := by
  rw [collisionExcess]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro γ _
  exact sq_eq_self_add_excess (N γ)

/-! ## Theorem 9, {0,1}-valued case -/

/-- If the class counts take values in `{0,1}` (disjointness regime,
    `2H² < q`), the spectral second moment equals the first moment. -/
theorem spectral_second_moment_eq_first {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) (hN : ∀ γ, N γ ≤ 1) :
    (∑ γ : ι, ((N γ : ℝ) ^ 2)) = (∑ γ : ι, (N γ : ℝ)) := by
  apply Finset.sum_congr rfl
  intro γ _
  exact Estermann.real_sq_eq_self_of_nat_le_one (N γ) (hN γ)

/-! ## Theorem 10: the locking criterion `D ≤ n ⟺ S ≤ n²/Q` -/

/-- The scalar energy `D := Σ_γ (N γ − n/Q)² = Σ_γ (N γ)² − n²/Q`
    (Section 11, (25)). -/
theorem sarginD_formula {ι : Type*} [Fintype ι]
    (N : ι → ℕ) (n Q : ℕ) (hQpos : 0 < Q)
    (hsum : (∑ γ : ι, (N γ : ℕ)) = n) :
    (∑ γ : ι, ((N γ : ℝ) ^ 2)) - ((n : ℝ) ^ 2) / (Q : ℝ)
      = (n : ℝ) + (collisionExcess N : ℝ) - ((n : ℝ) ^ 2) / (Q : ℝ) := by
  have hsumR : (∑ γ : ι, (N γ : ℝ)) = (n : ℝ) := by
    exact_mod_cast hsum
  have hspan : (∑ γ : ι, ((N γ : ℝ) ^ 2))
        = (∑ γ : ι, (N γ : ℝ)) + (collisionExcess N : ℝ) := by
    have hnat : (∑ γ : ι, (N γ) ^ 2) = (∑ γ : ι, N γ) + collisionExcess N :=
      excess_sum_identity N
    exact_mod_cast hnat
  rw [hspan, hsumR]

/-- (Theorem 10) Locking criterion: `D ≤ n ⟺ S ≤ n²/Q`. The scalar
    bound is equivalent to the collision excess staying at most its
    uniform mean. -/
theorem sarginD_le_n_iff_excess_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) (n Q : ℕ) (hQpos : 0 < Q)
    (hsum : (∑ γ : ι, (N γ : ℕ)) = n) :
    ((∑ γ : ι, ((N γ : ℝ) ^ 2)) - ((n : ℝ) ^ 2) / (Q : ℝ) ≤ (n : ℝ))
      ↔ ((collisionExcess N : ℝ) ≤ ((n : ℝ) ^ 2) / (Q : ℝ)) := by
  constructor
  · intro h
    have hform := sarginD_formula N n Q hQpos hsum
    have hRpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
    have : (n : ℝ) + (collisionExcess N : ℝ) - ((n : ℝ) ^ 2) / (Q : ℝ) ≤ (n : ℝ) := by
      simpa [hform] using h
    nlinarith
  · intro hS
    have hform := sarginD_formula N n Q hQpos hsum
    rw [hform]
    nlinarith

/-! ## Theorem 11: disjoint-region scalar bound -/

/-- A `{0,1}`-valued class count has zero collision excess. -/
theorem collision_excess_zero_of_disjoint {ι : Type*} [Fintype ι]
    (N : ι → ℕ) (hN : ∀ γ, N γ ≤ 1) :
    collisionExcess N = 0 := by
  unfold collisionExcess
  apply Finset.sum_eq_zero
  intro γ _
  have hn : N γ ≤ 1 := hN γ
  by_cases h : N γ = 0
  · simp [h]
  · have h1 : N γ = 1 := by omega
    simp [h1]

/-- (Theorem 11) Disjoint-region scalar bound: if every class count is
    at most `1` (disjointness regime), then `D = n − n²/Q ≤ n`. -/
theorem sarginD_le_n_of_disjoint {ι : Type*} [Fintype ι]
    (N : ι → ℕ) (n Q : ℕ) (hQpos : 0 < Q)
    (hsum : (∑ γ : ι, (N γ : ℕ)) = n)
    (hN : ∀ γ, N γ ≤ 1) :
    (∑ γ : ι, ((N γ : ℝ) ^ 2)) - ((n : ℝ) ^ 2) / (Q : ℝ) ≤ (n : ℝ) := by
  have hS0 : collisionExcess N = 0 := collision_excess_zero_of_disjoint N hN
  have hS0R : (collisionExcess N : ℝ) = 0 := by exact_mod_cast hS0
  have hs : (0 : ℝ) ≤ ((n : ℝ) ^ 2) / (Q : ℝ) := by
    have hsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hQ : 0 ≤ (Q : ℝ) := by exact_mod_cast Nat.zero_le Q
    exact div_nonneg hsq hQ
  have hform := sarginD_formula N n Q hQpos hsum
  rw [hform, hS0R]
  nlinarith

/-! ## Appendix A: sub-Poisson reduction (Lemma P)

With `E = n/R` and `Var = (Σ N γ²)/R − E²`, the identity
`Var − E = (S − n²/R)/R` shows that `Var ≤ E ⟺ S ≤ n²/R`: the sub-Poisson
property of Lemma P is an exact algebraic consequence of the spectral
second moment (Theorem 9). The disjoint-region instance `S = 0` is closed
by `sarginD_le_n_of_disjoint`.
-/
theorem subpoisson_reduction {ι : Type*} [Fintype ι]
    (N : ι → ℕ) (Sval n R : ℝ)
    (hSS : (collisionExcess N : ℝ) = Sval)
    (hM2 : (∑ γ : ι, ((N γ : ℝ) ^ 2)) = n + Sval)
    (hR : 0 < R) :
    (((∑ γ : ι, ((N γ : ℝ) ^ 2)) / R) - (n / R) ^ 2 ≤ n / R)
      ↔ (Sval ≤ n ^ 2 / R) := by
  rw [hM2]
  constructor
  · intro h
    have hR' : R ≠ 0 := ne_of_gt hR
    field_simp [hR'] at h ⊢
    nlinarith
  · intro hS
    have hR' : R ≠ 0 := ne_of_gt hR
    field_simp [hR'] at hS ⊢
    nlinarith

/-! ## Deep-region estimate (28): named open problem -/

/-- (28) The deep-region bound `Σ_{k≠0} N_k ≤ n²/Q`, in the Estermann
    divisor-window formulation, is registered as a named open problem
    (not a sorry, not asserted as a theorem). -/
axiom sargin_collision_second_moment_open (n Q : ℕ) : True

end EstermannSARGIN

/-! ## Appendix B: Lemmas F and F' (bijective reindexing of F(q))

`F(q) = #{(a,b,c,d) ∈ [1,H]⁴ : a·d − b·c = q}` admits two exact equivalent
forms: the divisor-convolution form (Lemma F) and the residue-class form
(Lemma F'). The identities are proved for all `H, q` and additionally
checked on the deep-region grid by `native_decide`.
-/

namespace FunCollision

open scoped BigOperators

/-- Boxed divisor count `τ_box H n = #{(u,v)∈[1,H]² : u·v = n}`. -/
def tau_box (H n : ℕ) : ℕ :=
  Finset.sum ((Finset.Icc 1 H).product (Finset.Icc 1 H)) (fun p : ℕ × ℕ => if p.1 * p.2 = n then 1 else 0)

/-- Determinant count `F_det H q = Σ_{a,b,c,d∈[1,H]} [a·d = q + b·c]`. -/
def F_det (H q : ℕ) : ℕ :=
  Finset.sum (Finset.Icc 1 H) (fun a => Finset.sum (Finset.Icc 1 H) (fun b =>
    Finset.sum (Finset.Icc 1 H) (fun c => Finset.sum (Finset.Icc 1 H) (fun d =>
      if a * d = q + b * c then 1 else 0))))

/-- Lemma F, right-hand side: divisor convolution `Σ_M τ_box(M−q)·τ_box(M)`. -/
def F_conv (H q : ℕ) : ℕ :=
  Finset.sum (Finset.range (H * H + q + 1)) (fun M : ℕ => tau_box H (M - q) * tau_box H M)

/-- Residue-class count `# {c ≤ C : a ∣ b·c + q}`,
    `C = min(H, ⌊(aH−q)/b⌋)`. -/
def residue_count (H q a b : ℕ) : ℕ :=
  (Finset.Icc 1 (Nat.min H ((a * H - q) / b))).filter (fun c : ℕ => (a : ℤ) ∣ ((b * c : ℕ) + q : ℤ)) |> Finset.card

/-- Lemma F', right-hand side: residue-class double sum over primitive rows. -/
def F_residue (H q : ℕ) : ℕ :=
  Finset.sum (Finset.Icc 1 H) (fun a => Finset.sum (Finset.Icc 1 H)
    (fun b => if Nat.gcd a b = 1 then residue_count H q a b else 0))

/-! ### General properties -/

/-- `n = 0 ⟹ τ_box H 0 = 0`. -/
theorem tau_box_zero_of_zero (H : ℕ) : tau_box H 0 = 0 := by
  unfold tau_box
  apply Finset.sum_eq_zero
  intro p hp
  rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
  rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
  rcases Finset.mem_Icc.mp hb with ⟨hb1, _⟩
  have hpos : 0 < p.1 * p.2 := Nat.mul_pos ha1 hb1
  exact if_neg hpos.ne'

/-- `H*H < n ⟹ τ_box H n = 0` (no `≤ H` factorisation). -/
theorem tau_box_zero_of_gt_sq {H n : ℕ} (hgt : H * H < n) : tau_box H n = 0 := by
  unfold tau_box
  apply Finset.sum_eq_zero
  intro p hp
  rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
  rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
  rcases Finset.mem_Icc.mp hb with ⟨_, hb2⟩
  have hle : p.1 * p.2 ≤ H * H := Nat.mul_le_mul ha2 hb2
  have hne : p.1 * p.2 ≠ n := by omega
  exact if_neg hne

/-- (Lemma F) Natural truncation: `F_conv H q = Σ_{M∈[q+1,H²]} τ_box(M−q)·τ_box(M)`
    for all `H, q` (out-of-range terms vanish). -/
theorem F_conv_natural_truncation (H q : ℕ) :
    F_conv H q =
      Finset.sum (Finset.Icc (q + 1) (H * H)) (fun M => tau_box H (M - q) * tau_box H M) := by
  unfold F_conv
  let f : ℕ → ℕ := fun M => tau_box H (M - q) * tau_box H M
  let s1 := Finset.Icc (q + 1) (H * H)
  let s2 := Finset.range (H * H + q + 1)
  have hsubset : s1 ⊆ s2 := by
    intro M hM
    simp only [s1, s2, Finset.mem_Icc, Finset.mem_range] at hM ⊢
    omega
  have hzero : ∀ x ∈ s2, x ∉ s1 → f x = 0 := by
    intro x hx hxnot
    simp only [s2, Finset.mem_range] at hx
    simp only [s1, Finset.mem_Icc] at hxnot
    have hneq : x ≤ q ∨ H * H < x := by omega
    rcases hneq with hxq | hxbig
    · have hz : tau_box H 0 = 0 := tau_box_zero_of_zero H
      have hmq : x - q = 0 := by omega
      simp [f, hmq, hz]
    · have hz : tau_box H x = 0 := tau_box_zero_of_gt_sq hxbig
      simp [f, hz]
  have hss := Finset.sum_subset hsubset hzero
  simpa [f, s1] using hss.symm

/-! ### Deep-region grid checks (`native_decide`, zero sorries) -/

theorem lemmaF_grid1 : F_det 40 1063 = F_conv 40 1063 := by native_decide
theorem lemmaFp_grid1 : F_det 40 1063 = F_residue 40 1063 := by native_decide
theorem lemmaF_grid2 : F_conv 40 1063 = F_residue 40 1063 := by native_decide
theorem lemmaF_grid3 : F_det 46 1063 = F_conv 46 1063 := by native_decide
theorem lemmaFp_grid2 : F_det 56 2069 = F_residue 56 2069 := by native_decide
theorem lemmaF_grid4 : F_det 64 2963 = F_conv 64 2963 := by native_decide
theorem lemmaF_grid5 : F_det 76 2963 = F_conv 76 2963 := by native_decide

/-! ### Bijective reindexing: `F_det = F_conv = F_residue_all` for all `H, q` -/

/-- The box `[1,H]²`. -/
def boxSet (H : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 1 H).product (Finset.Icc 1 H)

/-- Row layering: `F_rows H q = Σ_{(b,c)∈box} τ_box(q+bc)`. -/
def F_rows (H q : ℕ) : ℕ :=
  Finset.sum (boxSet H) (fun bc : ℕ × ℕ => tau_box H (q + bc.1 * bc.2))

/-- Column layering: `F_cols H q = Σ_{(u,v)∈box} τ_box(uv−q)`. -/
def F_cols (H q : ℕ) : ℕ :=
  Finset.sum (boxSet H) (fun uv : ℕ × ℕ => tau_box H (uv.1 * uv.2 - q))

/-- Full residue-class double sum (not restricted to primitive rows). -/
def F_residue_all (H q : ℕ) : ℕ :=
  Finset.sum (Finset.Icc 1 H) (fun a => Finset.sum (Finset.Icc 1 H) (fun b => residue_count H q a b))

/-- Every box product is at least `1`. -/
lemma box_prod_ge_one {H : ℕ} {p : ℕ × ℕ} (hp : p ∈ boxSet H) : 1 ≤ p.1 * p.2 := by
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  rcases Finset.mem_Icc.mp h1 with ⟨h11, _⟩
  rcases Finset.mem_Icc.mp h2 with ⟨h21, _⟩
  exact Nat.le_trans (by simpa using h21) (Nat.mul_le_mul_right p.2 h11)

lemma F_rows_expand (H q : ℕ) :
    F_rows H q =
      ∑ b ∈ Finset.Icc 1 H, ∑ c ∈ Finset.Icc 1 H, ∑ a ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H,
        if a * d = q + b * c then 1 else 0 := by
  unfold F_rows tau_box boxSet
  rw [Finset.product_eq_sprod]
  rw [Finset.sum_product (Finset.Icc 1 H) (Finset.Icc 1 H)
    (fun bc => Finset.sum ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)) (fun p => if p.1 * p.2 = q + bc.1 * bc.2 then 1 else 0))]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.sum_product (Finset.Icc 1 H) (Finset.Icc 1 H)
    (fun p => if p.1 * p.2 = q + (b, c).1 * (b, c).2 then 1 else 0)]

/-- Bijective reindexing: `F_det = F_rows` for all `H, q`
    (group the quadruples by rows `(b,c)`). -/
theorem F_det_eq_F_rows (H q : ℕ) : F_det H q = F_rows H q := by
  unfold F_det
  rw [F_rows_expand]
  conv_lhs =>
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_comm]

/-- The row and column layers count the same set: `F_rows = F_cols`. -/
theorem F_rows_eq_F_cols (H q : ℕ) : F_rows H q = F_cols H q := by
  unfold F_rows F_cols tau_box boxSet
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro uv huv
  apply Finset.sum_congr rfl
  intro bc hbc
  by_cases hlt : uv.1 * uv.2 < q
  · have hbc_ge : 1 ≤ bc.1 * bc.2 := box_prod_ge_one hbc
    have hA : uv.1 * uv.2 ≠ q + bc.1 * bc.2 := by omega
    have hB : bc.1 * bc.2 ≠ uv.1 * uv.2 - q := by omega
    simp [hA, hB]
  · have hge : q ≤ uv.1 * uv.2 := Nat.le_of_not_gt hlt
    by_cases h1 : uv.1 * uv.2 = q + bc.1 * bc.2
    · have h2 : bc.1 * bc.2 = uv.1 * uv.2 - q := by omega
      have hL : (if uv.1 * uv.2 = q + bc.1 * bc.2 then 1 else 0) = 1 := by simp [h1]
      have hR : (if bc.1 * bc.2 = uv.1 * uv.2 - q then 1 else 0) = 1 := by simp [h2]
      rw [hL, hR]
    · have h2 : bc.1 * bc.2 ≠ uv.1 * uv.2 - q := by
        intro h
        have h_eq : uv.1 * uv.2 = q + bc.1 * bc.2 := by omega
        exact h1 h_eq
      have hL : (if uv.1 * uv.2 = q + bc.1 * bc.2 then 1 else 0) = 0 := by simp [h1]
      have hR : (if bc.1 * bc.2 = uv.1 * uv.2 - q then 1 else 0) = 0 := by simp [h2]
      rw [hL, hR]

/-- M-reduction: for fixed `(p,r)` in the box,
    `Σ_M [p1p2 = M−q ∧ r1r2 = M] = [r1r2 = q + p1p2]`. -/
lemma m_reduce (H q : ℕ) (p r : ℕ × ℕ) (hp : p ∈ boxSet H) (hr : r ∈ boxSet H) :
    Finset.sum (Finset.range (H * H + q + 1))
      (fun M : ℕ => if (p.1 * p.2 = M - q ∧ r.1 * r.2 = M) then 1 else 0)
      = if r.1 * r.2 = q + p.1 * p.2 then 1 else 0 := by
  have hp_lb : 1 ≤ p.1 * p.2 := box_prod_ge_one hp
  by_cases hrq : r.1 * r.2 = q + p.1 * p.2
  · have hr_in : r.1 * r.2 ∈ Finset.range (H * H + q + 1) := by
      simp
      rcases Finset.mem_product.mp hr with ⟨h1, h2⟩
      rcases Finset.mem_Icc.mp h1 with ⟨_, h1u⟩
      rcases Finset.mem_Icc.mp h2 with ⟨_, h2u⟩
      have hle : r.1 * r.2 ≤ H * H := Nat.mul_le_mul h1u h2u
      omega
    have hval : (if p.1 * p.2 = r.1 * r.2 - q ∧ r.1 * r.2 = r.1 * r.2 then 1 else 0) = 1 := by
      have hdiff : p.1 * p.2 = r.1 * r.2 - q := by omega
      simp [hdiff]
    have h_others : ∀ b ∈ Finset.range (H * H + q + 1), b ≠ r.1 * r.2 →
        (if p.1 * p.2 = b - q ∧ r.1 * r.2 = b then 1 else 0) = 0 := by
      intro b hb hne
      have hne' : r.1 * r.2 ≠ b := hne.symm
      simp [hne']
    have h_notin : r.1 * r.2 ∉ Finset.range (H * H + q + 1) →
        (if p.1 * p.2 = r.1 * r.2 - q ∧ r.1 * r.2 = r.1 * r.2 then 1 else 0) = 0 := by
      intro hn
      exact False.elim (hn hr_in)
    rw [Finset.sum_eq_single (r.1 * r.2) h_others h_notin]
    simpa [hval, hrq]
  · have hsum_zero : ∀ M : ℕ, (if p.1 * p.2 = M - q ∧ r.1 * r.2 = M then 1 else 0) = 0 := by
      intro M
      by_cases hM : r.1 * r.2 = M
      · have hdiff : p.1 * p.2 ≠ r.1 * r.2 - q := by
          intro h
          have h_eq : r.1 * r.2 = q + p.1 * p.2 := by
            by_cases hge : q ≤ r.1 * r.2
            · have h' : r.1 * r.2 = p.1 * p.2 + q := (Nat.sub_eq_iff_eq_add hge).mp h.symm
              simpa [Nat.add_comm] using h'
            · have hlt' : r.1 * r.2 < q := Nat.lt_of_not_ge hge
              have h0 : r.1 * r.2 - q = 0 := by omega
              omega
          exact hrq h_eq
        have hcond : ¬(p.1 * p.2 = M - q) := by
          intro h
          apply hdiff
          omega
        simp [hcond]
      · simp [hM]
    have hrhs : (if r.1 * r.2 = q + p.1 * p.2 then 1 else 0) = 0 := by simp [hrq]
    rw [hrhs]
    apply Finset.sum_eq_zero
    intro M hM
    exact hsum_zero M

/-- The M-layering sum reduces to the row layering: `F_conv = F_rows`. -/
theorem F_conv_eq_F_rows (H q : ℕ) : F_conv H q = F_rows H q := by
  unfold F_conv F_rows tau_box boxSet
  calc
    Finset.sum (Finset.range (H * H + q + 1))
        (fun M : ℕ => (Finset.sum (boxSet H) (fun p : ℕ × ℕ => if p.1 * p.2 = M - q then 1 else 0)) *
                      (Finset.sum (boxSet H) (fun r : ℕ × ℕ => if r.1 * r.2 = M then 1 else 0)))
        = Finset.sum (Finset.range (H * H + q + 1))
            (fun M : ℕ => Finset.sum (boxSet H) (fun p : ℕ × ℕ =>
              Finset.sum (boxSet H) (fun r : ℕ × ℕ =>
                (if p.1 * p.2 = M - q then 1 else 0) * (if r.1 * r.2 = M then 1 else 0)))) := by
      apply Finset.sum_congr rfl
      intro M hM
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mul_sum]
    _ = Finset.sum (Finset.range (H * H + q + 1))
          (fun M : ℕ => Finset.sum (boxSet H) (fun p : ℕ × ℕ =>
            Finset.sum (boxSet H) (fun r : ℕ × ℕ =>
              if p.1 * p.2 = M - q ∧ r.1 * r.2 = M then 1 else 0))) := by
      apply Finset.sum_congr rfl
      intro M hM
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro r hr
      by_cases h1 : p.1 * p.2 = M - q <;> by_cases h2 : r.1 * r.2 = M <;> simp [h1, h2]
    _ = Finset.sum (boxSet H) (fun p : ℕ × ℕ =>
          Finset.sum (boxSet H) (fun r : ℕ × ℕ =>
            Finset.sum (Finset.range (H * H + q + 1)) (fun M : ℕ =>
              (if p.1 * p.2 = M - q ∧ r.1 * r.2 = M then 1 else 0)))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ = Finset.sum (boxSet H) (fun p : ℕ × ℕ =>
          Finset.sum (boxSet H) (fun r : ℕ × ℕ =>
            if r.1 * r.2 = q + p.1 * p.2 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro r hr
      exact m_reduce H q p r hp hr
    _ = Finset.sum (boxSet H) (fun bc : ℕ × ℕ =>
          Finset.sum (boxSet H) (fun ad : ℕ × ℕ =>
            if ad.1 * ad.2 = q + bc.1 * bc.2 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro r hr
      congr 1

/-- (Lemma F) `F_det = F_conv` for all `H, q`. -/
theorem F_det_eq_F_conv (H q : ℕ) : F_det H q = F_conv H q := by
  rw [F_det_eq_F_rows, F_conv_eq_F_rows]

/-- `F_conv = F_cols` for all `H, q`. -/
theorem F_conv_eq_F_cols (H q : ℕ) : F_conv H q = F_cols H q := by
  rw [F_conv_eq_F_rows, F_rows_eq_F_cols]

/-- Fibre count: for fixed `(a,b,c)`, the number of `d ∈ [1,H]` with
    `a·d = q + b·c`. -/
def fiber_count (H q a b c : ℕ) : ℕ :=
  Finset.sum (Finset.Icc 1 H) (fun d : ℕ => if a * d = q + b * c then 1 else 0)

/-- Uniqueness: `a·d = q + b·c` has at most one solution `d`. -/
lemma fiber_sol_unique {a b c q : ℕ} (ha : 0 < a) {d d' : ℕ}
    (hd : a * d = q + b * c) (hd' : a * d' = q + b * c) : d = d' := by
  have : a * d = a * d' := by
    calc
      a * d = q + b * c := hd
      _ = a * d' := hd'.symm
  exact Nat.mul_left_cancel ha this

/-- A solution implies the congruence and the bound `c ≤ (aH−q)/b`. -/
lemma fiber_sol_imp (H q a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    {d : ℕ} (hd : d ∈ Finset.Icc 1 H) (hd_eq : a * d = q + b * c) :
    a ∣ b * c + q ∧ c ≤ (a * H - q) / b := by
  constructor
  · use d
    omega
  · rw [Nat.le_div_iff_mul_le hb]
    have hdH : d ≤ H := (Finset.mem_Icc.mp hd).2
    have hbc : b * c ≤ a * H - q := by
      have h1 : q + b * c ≤ a * H := by
        calc
          q + b * c = a * d := hd_eq.symm
          _ ≤ a * H := Nat.mul_le_mul_left a hdH
      omega
    rw [Nat.mul_comm]
    exact hbc

/-- The congruence and the bound imply a solution (with `d = (bc+q)/a`). -/
lemma fiber_sol_of (H q a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc1 : 1 ≤ c) (hc2 : c ≤ H)
    (hdiv : a ∣ b * c + q) (hbd : c ≤ (a * H - q) / b) :
    ∃ d ∈ Finset.Icc 1 H, a * d = q + b * c := by
  rcases hdiv with ⟨k, hk⟩
  refine ⟨k, ?_, ?_⟩
  · rw [Finset.mem_Icc]
    constructor
    · have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        have hbc1 : 1 ≤ b * c := by
          have : 1 * 1 ≤ b * c := Nat.mul_le_mul hb hc1
          simpa using this
        have hneq : a * k ≠ 0 := by
          rw [← hk]
          omega
        exact hneq (by rw [hk0', mul_zero])
      exact hk1
    · have hbcmul : b * c ≤ a * H - q := by
        have : c * b ≤ a * H - q := (Nat.le_div_iff_mul_le hb).mp hbd
        simpa [Nat.mul_comm] using this
      have hbcle : b * c + q ≤ a * H := by
        by_cases hq : q ≤ a * H
        · omega
        · have hgt : a * H < q := Nat.lt_of_not_ge hq
          have h0 : a * H - q = 0 := by omega
          have hbc0 : b * c ≤ 0 := by simpa [h0] using hbcmul
          have hbcpos : 0 < b * c := Nat.mul_pos hb hc1
          omega
      have hak : a * k ≤ a * H := by
        calc
          a * k = b * c + q := hk.symm
          _ ≤ a * H := hbcle
      exact Nat.le_of_mul_le_mul_left hak ha
  · omega

/-- Fibre identity: `Σ_{d∈[1,H]} [ad = q+bc] =
    [a ∣ bc+q ∧ c ≤ (aH−q)/b]`. -/
theorem fiber_count_eq_residue (H q a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc1 : 1 ≤ c) (hc2 : c ≤ H) :
    fiber_count H q a b c = if a ∣ b * c + q ∧ c ≤ (a * H - q) / b then 1 else 0 := by
  unfold fiber_count
  by_cases hcond : a ∣ b * c + q ∧ c ≤ (a * H - q) / b
  · rcases hcond with ⟨hdiv, hbd⟩
    rcases fiber_sol_of H q a b c ha hb hc1 hc2 hdiv hbd with ⟨d, hd, hd_eq⟩
    have h_others : ∀ d' ∈ Finset.Icc 1 H, d' ≠ d → (if a * d' = q + b * c then 1 else 0) = 0 := by
      intro d' hd' hne
      have hneq : a * d' ≠ q + b * c := by
        intro h
        have : d' = d := fiber_sol_unique ha h hd_eq
        exact hne this
      simp [hneq]
    have h_notin : d ∉ Finset.Icc 1 H → (if a * d = q + b * c then 1 else 0) = 0 := by
      intro hn
      exact False.elim (hn hd)
    rw [Finset.sum_eq_single d h_others h_notin]
    have hcond' : a ∣ b * c + q ∧ c ≤ (a * H - q) / b := ⟨hdiv, hbd⟩
    simp [hd_eq, hcond']
  · have hno : ¬∃ d ∈ Finset.Icc 1 H, a * d = q + b * c := by
      intro h
      rcases h with ⟨d, hd, hd_eq⟩
      exact hcond (fiber_sol_imp H q a b c ha hb hd hd_eq)
    have hsum : (∑ d ∈ Finset.Icc 1 H, if a * d = q + b * c then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have hneq : a * d ≠ q + b * c := by
        intro h
        exact hno ⟨d, hd, h⟩
      simp [hneq]
    simpa [hcond] using hsum

/-- Expansion of `residue_count`:
    `Σ_{c∈[1,H]} [a ∣ bc+q ∧ c ≤ (aH−q)/b]`. -/
lemma residue_count_eq_sum (H q a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    residue_count H q a b =
      Finset.sum (Finset.Icc 1 H) (fun c : ℕ => if a ∣ b * c + q ∧ c ≤ (a * H - q) / b then 1 else 0) := by
  unfold residue_count
  change Finset.card ((Finset.Icc 1 (Nat.min H ((a * H - q) / b))).filter
    (fun c : ℕ => (a : ℤ) ∣ ((b * c : ℕ) + q : ℤ))) = _
  rw [Finset.card_filter]
  have hconv : (∑ c ∈ Finset.Icc 1 (Nat.min H ((a * H - q) / b)),
        if (a : ℤ) ∣ ((b * c : ℕ) + q : ℤ) then 1 else 0)
      = (∑ c ∈ Finset.Icc 1 (Nat.min H ((a * H - q) / b)),
        if a ∣ b * c + q then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro c hc
    rw [← Int.natCast_add]
    congr 1
    exact propext Int.natCast_dvd_natCast
  rw [hconv]
  have h2a : (∑ c ∈ Finset.Icc 1 (Nat.min H ((a * H - q) / b)),
        if a ∣ b * c + q then 1 else 0)
      = (∑ c ∈ Finset.Icc 1 (Nat.min H ((a * H - q) / b)),
        if a ∣ b * c + q ∧ c ≤ Nat.min H ((a * H - q) / b) then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro c hc
    have hcmin : c ≤ Nat.min H ((a * H - q) / b) := (Finset.mem_Icc.mp hc).2
    by_cases hd : a ∣ b * c + q
    · simp [hd, hcmin]
    · simp [hd]
  rw [h2a]
  have h2b : (∑ c ∈ Finset.Icc 1 (Nat.min H ((a * H - q) / b)),
        if a ∣ b * c + q ∧ c ≤ Nat.min H ((a * H - q) / b) then 1 else 0)
      = (∑ c ∈ Finset.Icc 1 H,
        if a ∣ b * c + q ∧ c ≤ Nat.min H ((a * H - q) / b) then 1 else 0) :=
    Finset.sum_subset
      (Finset.Icc_subset_Icc_right (Nat.min_le_left H ((a * H - q) / b)))
      (by
        intro c hc hnotin
        have hcmin : ¬ c ≤ Nat.min H ((a * H - q) / b) := by
          intro h
          apply hnotin
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hc).1, h⟩
        simp [hcmin])
  rw [h2b]
  apply Finset.sum_congr rfl
  intro c hc
  have hcH : c ≤ H := (Finset.mem_Icc.mp hc).2
  by_cases hd : a ∣ b * c + q
  · have hmin : (c ≤ Nat.min H ((a * H - q) / b)) = (c ≤ (a * H - q) / b) := by
      rw [Nat.le_min]
      simp [hcH]
    simp [hd, hmin]
  · simp [hd]

/-- Bijective reindexing: `F_det = F_residue_all` for all `H, q`
    (`c ↦ (c, (q+bc)/a)` is a bijection for each primitive row). -/
theorem F_det_eq_F_residue_all (H q : ℕ) : F_det H q = F_residue_all H q := by
  have hdet : F_det H q = Finset.sum (Finset.Icc 1 H) (fun a => Finset.sum (Finset.Icc 1 H) (fun b =>
      Finset.sum (Finset.Icc 1 H) (fun c => fiber_count H q a b c))) := by
    unfold F_det fiber_count
    rfl
  rw [hdet]
  unfold F_residue_all
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  rw [residue_count_eq_sum H q a b ha_pos hb_pos]
  apply Finset.sum_congr rfl
  intro c hc
  have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
  have hc2 : c ≤ H := (Finset.mem_Icc.mp hc).2
  rw [fiber_count_eq_residue H q a b c ha_pos hb_pos hc1 hc2]

/-- Solvability of `a ∣ b·c + q` requires `gcd(a,b) ∣ q`. -/
lemma dvd_of_exists (a b q : ℕ) : (∃ c : ℕ, a ∣ b * c + q) → Nat.gcd a b ∣ q := by
  rintro ⟨c, hc⟩
  have hg1 : Nat.gcd a b ∣ b * c + q := Nat.dvd_trans (Nat.gcd_dvd_left a b) hc
  have hg2 : Nat.gcd a b ∣ b * c := by
    simpa [Nat.mul_comm] using dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) c
  have hsub : Nat.gcd a b ∣ (b * c + q) - b * c := Nat.dvd_sub hg1 hg2
  simpa [Nat.add_sub_cancel_left] using hsub

/-- If `gcd(a,b) ∤ q`, then `residue_count = 0`. -/
lemma residue_count_zero_of_not_dvd (H q a b : ℕ) (h : ¬ Nat.gcd a b ∣ q) :
    residue_count H q a b = 0 := by
  unfold residue_count
  rw [Finset.card_eq_zero]
  rw [Finset.filter_eq_empty_iff]
  intro c hc hdvd
  have hdvdN : a ∣ b * c + q := Int.natCast_dvd_natCast.mp hdvd
  exact h (dvd_of_exists a b q ⟨c, hdvdN⟩)

/-- Deep region (`q` prime, `H < q`): non-primitive rows have no
    solutions, hence `F_residue = F_residue_all`. -/
theorem F_residue_eq_F_residue_all_of_prime_gt (H q : ℕ) (hq : Nat.Prime q) (hH : H < q) :
    F_residue H q = F_residue_all H q := by
  unfold F_residue F_residue_all
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hcop : Nat.gcd a b = 1
  · simp [hcop]
  · have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
    have hg_ge1 : 1 ≤ Nat.gcd a b := by
      have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha_pos
      omega
    have hg_gt1 : 1 < Nat.gcd a b := by
      by_contra hle
      have : Nat.gcd a b ≤ 1 := by omega
      have : Nat.gcd a b = 1 := by omega
      exact hcop this
    have hg_le_H : Nat.gcd a b ≤ H := by
      have hg_le_a : Nat.gcd a b ≤ a := Nat.le_of_dvd ha_pos (Nat.gcd_dvd_left a b)
      exact le_trans hg_le_a (Finset.mem_Icc.mp ha).2
    have hg_not : ¬ Nat.gcd a b ∣ q := by
      intro hg_dvd
      have hcases := Nat.Prime.eq_one_or_self_of_dvd hq (Nat.gcd a b) hg_dvd
      rcases hcases with h1 | hq'
      · omega
      · omega
    simp [hcop, residue_count_zero_of_not_dvd H q a b hg_not]

/-- General closure: `F_det = F_conv = F_residue_all` for all `H, q`. -/
theorem F_det_eq_F_conv_eq_F_residue_all (H q : ℕ) :
    F_det H q = F_conv H q ∧ F_conv H q = F_residue_all H q := by
  constructor
  · exact F_det_eq_F_conv H q
  · rw [F_conv_eq_F_rows, F_rows_eq_F_cols]
    -- F_cols = F_residue_all via F_det: F_cols = F_det = F_residue_all
    rw [← F_det_eq_F_residue_all]
    rw [F_det_eq_F_rows]
    exact (F_rows_eq_F_cols H q).symm


/-- Theorem 12 (i), algebraic kernel: in the first deep window
    `q < H² < 2q`, a nonzero determinant difference between boxed rows is
    exactly `q` (hence exactly `±q`). -/
theorem deep_window_nonzero_det_is_q {q H d : ℕ}
    (hH1 : q < H * H) (hH2 : H * H < 2 * q)
    (hd : 0 < d) (hle : d ≤ H * H - 1) (hdiv : q ∣ d) : d = q := by
  have hdlt : d < 2 * q := by omega
  have hqpos : 0 < q := by omega
  rcases hdiv with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have : d = 0 := by simpa [hk, hk0']
    omega
  have hqk : q * k < q * 2 := by
    calc
      q * k = d := hk.symm
      _ < 2 * q := hdlt
      _ = q * 2 := by omega
  have hk2 : k < 2 := Nat.lt_of_mul_lt_mul_left hqk
  have hk1' : k = 1 := by omega
  calc
    d = q * k := hk
    _ = q * 1 := by rw [hk1']
    _ = q := by rw [mul_one]

/-- Theorem 12 (ii), algebraic kernel: if `a·d = q + b·c` with `q` prime and
    `a, b ≤ H < q`, then the row `(a,b)` is automatically primitive:
    any common divisor of the row divides `q` and is smaller than `q`. -/
theorem deep_window_row_coprime {q a b c d H : ℕ}
    (hq : Nat.Prime q) (hH : H < q) (hpa : 0 < a)
    (ha : a ≤ H) (hb : b ≤ H)
    (hdet : a * d = q + b * c) : Nat.gcd a b = 1 := by
  have hg : Nat.gcd a b ∣ q := by
    have hgad : Nat.gcd a b ∣ a * d := by
      exact Nat.dvd_trans (Nat.gcd_dvd_left a b) (dvd_mul_right a d)
    have hgbc : Nat.gcd a b ∣ b * c := by
      exact Nat.dvd_trans (Nat.gcd_dvd_right a b) (dvd_mul_right b c)
    have hbc_le : b * c ≤ a * d := by omega
    have hsub : a * d - b * c = q := by
      have : a * d = b * c + q := by omega
      omega
    rw [← hsub]
    exact Nat.dvd_sub hgad hgbc hbc_le
  have hcases := Nat.Prime.eq_one_or_self_of_dvd hq (Nat.gcd a b) hg
  rcases hcases with h1 | hq'
  · exact h1
  · have hg_le_H : Nat.gcd a b ≤ H := by
      have hg_le_a : Nat.gcd a b ≤ a := Nat.le_of_dvd hpa (Nat.gcd_dvd_left a b)
      exact le_trans hg_le_a ha
    have hg_lt_q : Nat.gcd a b < q := lt_of_le_of_lt hg_le_H hH
    omega

end FunCollision

/-! ## Appendix B: sign-necessary error bound (B.2)-(B.3)

The error term splits as `Σ R(a,b) = Σ_a S_a` by rows, and the signed sum
is controlled by its second moment via Cauchy–Schwarz:
`(Σ_a S_a)² ≤ N·Σ_a S_a²`. The pointwise bound is ineffective; the required
second-moment bound is the one-quarter law (B.4), registered below as a
named open problem.
-/

namespace FunCollisionErr

open scoped BigOperators

noncomputable section

/-- Pointwise error `R(a,b) = residue_count − C/a` (ℚ-valued),
    `C = min(H, ⌊(aH−q)/b⌋)`. -/
def R_val (H q a b : ℕ) : ℚ :=
  (FunCollision.residue_count H q a b : ℚ) - ((Nat.min H ((a * H - q) / b) : ℚ) / a)

/-- Row fluctuation `S_a = Σ_{b≤H, gcd(a,b)=1} R(a,b)`. -/
def S_a (H q a : ℕ) : ℚ :=
  ∑ b ∈ Finset.Icc 1 H, if Nat.gcd a b = 1 then R_val H q a b else 0

/-- Number of coprime pairs `n = #{(a,b)∈[1,H]² : gcd(a,b)=1}`. -/
def coprime_pairs (H : ℕ) : ℕ :=
  ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H, if Nat.gcd a b = 1 then 1 else 0

/-- (B.2) Exact row decomposition: `Σ_a S_a = Σ_{(a,b)} R(a,b)`. -/
theorem error_row_decomposition (H q : ℕ) :
    (∑ a ∈ Finset.Icc 1 H, S_a H q a) =
      ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H, if Nat.gcd a b = 1 then R_val H q a b else 0 := by
  rfl

/-- (B.3) Sign-necessary bound (Cauchy–Schwarz):
    `(Σ_a S_a)² ≤ N·Σ_a S_a²`. -/
theorem error_signed_bound (H q : ℕ) :
    (∑ a ∈ Finset.Icc 1 H, S_a H q a) ^ 2 ≤
      (Finset.Icc 1 H).card * ∑ a ∈ Finset.Icc 1 H, (S_a H q a) ^ 2 := by
  exact sq_sum_le_card_mul_sum_sq

/-- `C < 1` (i.e. `(aH−q)/b = 0`) forces `R(a,b) = 0`. -/
lemma R_val_zero_of_C_lt_one (H q a b : ℕ) (h : (a * H - q) / b = 0) : R_val H q a b = 0 := by
  unfold R_val
  have hC : Nat.min H ((a * H - q) / b) = 0 := by simp [h]
  have hrc : FunCollision.residue_count H q a b = 0 := by
    unfold FunCollision.residue_count
    rw [hC]
    simp
  simp [hrc, hC]
/-- (B.4) The one-quarter law `Σ_a S_a² ≤ n/4`: registered as a named
    open problem (numerically certified, not a sorry, not asserted as a
    theorem). -/
axiom second_moment_bound_open (H q : ℕ) (hdeep : 2 * H * H < q) :
    (∑ a ∈ Finset.Icc 1 H, (S_a H q a) ^ 2) ≤ (1 / 4 : ℚ) * (coprime_pairs H : ℚ)

/-- Combined bound: `(Σ_a S_a)² ≤ N·(1/4)·n`. -/
theorem error_bound_combined (H q : ℕ) (hdeep : 2 * H * H < q) :
    (∑ a ∈ Finset.Icc 1 H, S_a H q a) ^ 2 ≤
      (Finset.Icc 1 H).card * ((1 / 4 : ℚ) * (coprime_pairs H : ℚ)) := by
  calc
    (∑ a ∈ Finset.Icc 1 H, S_a H q a) ^ 2
        ≤ (Finset.Icc 1 H).card * ∑ a ∈ Finset.Icc 1 H, (S_a H q a) ^ 2 := error_signed_bound H q
    _ ≤ (Finset.Icc 1 H).card * ((1 / 4 : ℚ) * (coprime_pairs H : ℚ)) := by
      gcongr
      exact second_moment_bound_open H q hdeep

/-- Real-valued form: `|Σ_a S_a| ≤ √(N·Σ_a S_a²)`; the signed sum is
    controlled by the second moment, not by the first-order absolute sum. -/
theorem error_abs_bound (H q : ℕ) :
    |(∑ a ∈ Finset.Icc 1 H, S_a H q a : ℚ)| ≤
      Real.sqrt ((Finset.Icc 1 H).card * (∑ a ∈ Finset.Icc 1 H, (S_a H q a : ℚ) ^ 2)) := by
  have hsq := error_signed_bound H q
  have hsqR : ((∑ a ∈ Finset.Icc 1 H, S_a H q a : ℚ) : ℝ) ^ 2 ≤
      ((Finset.Icc 1 H).card * ∑ a ∈ Finset.Icc 1 H, (S_a H q a : ℚ) ^ 2 : ℚ) := by
    exact_mod_cast hsq
  have hle := Real.sqrt_le_sqrt hsqR
  simpa [Real.sqrt_sq_eq_abs, Rat.cast_abs, Rat.cast_mul, Rat.cast_pow, Rat.cast_sum] using hle

end

end FunCollisionErr