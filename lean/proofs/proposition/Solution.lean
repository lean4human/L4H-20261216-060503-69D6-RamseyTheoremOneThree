import Target
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Topology.Sion
import Mathlib.Tactic

open Finset

def ramseyWeighting {N : ℕ} (p : Fin N → ℝ) : Prop :=
  (∀ z, 0 ≤ p z ∧ p z ≤ 1) ∧ Finset.univ.sum p = 1

noncomputable def ramseyWeightOf {N : ℕ} (p : Fin N → ℝ) (V : Fin N → Prop) : ℝ := by
  classical
  exact (Finset.univ.filter V).sum p

noncomputable def ramseyScore {N : ℕ} (T : Fin N → Fin N → Prop)
    (p : Fin N → ℝ) (x : Fin N) : ℝ :=
  ramseyWeightOf p (T x) - ramseyWeightOf p (fun z => T z x)

noncomputable def ramseyDistance {N : ℕ} (T : Fin N → Fin N → Prop)
    (p : Fin N → ℝ) (x y : Fin N) : ℝ :=
  ramseyWeightOf p (fun z => (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z))

noncomputable def ramseyBall {N : ℕ} (T : Fin N → Fin N → Prop)
    (p : Fin N → ℝ) (y : Fin N) (radius : ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun x => ramseyDistance T p x y ≤ radius

def ramseyLemmaTwoOne : Prop :=
  ∀ (N : ℕ) (T : Fin N → Fin N → Prop), ramseyIsTournament T →
    ∀ (L : ℝ), 0 < L → ∀ p : Fin N → ℝ, ramseyWeighting p →
      (∀ z, p z ≤ 1 / L) → ∀ y radius, 0 ≤ radius →
        (ramseyBall T p y radius).sum p ≤ 4 * radius + 2 / L

def ramseyLemmaTwoTwo : Prop :=
  ∀ (N : ℕ) (T : Fin N → Fin N → Prop), ramseyIsTournament T →
    ∀ (L : ℝ), 0 < L → ∀ p : Fin N → ℝ, ramseyWeighting p →
      (∀ z, p z ≤ 1 / L) → ∀ x y, x ≠ y →
        ramseyScore T p y ≤ ramseyScore T p x →
        ramseyDistance T p x y ≤ 2 * ramseyWeightOf p (fun z => T x z ∧ T z y) + 2 / L

def ramseyLemmaTwoFour : Prop :=
  ∀ (N : ℕ) (T : Fin N → Fin N → Prop), ramseyIsTournament T →
    ∀ f : Fin N → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
      ∀ L : ℝ, 0 < L → L ≤ Finset.univ.sum f →
        ∃ p : Fin N → ℝ, ramseyWeighting p ∧ (∀ z, L * p z ≤ f z) ∧
          ∀ x y, 0 < p x → L * p y < f y → ramseyScore T p y ≤ ramseyScore T p x

def ramseyScattered {N : ℕ} (T : Fin N → Fin N → Prop)
    (p : Fin N → ℝ) (L : ℝ) (S : Finset (Fin N)) : Prop :=
  ∀ (y : Fin N) (t : ℕ), (S ∩ ramseyBall T p y ((t : ℝ) / L)).card ≤ t + 1

def ramseyLemmaThreeTwo : Prop :=
  ∀ (N : ℕ) (T : Fin N → Fin N → Prop), ramseyIsTournament T →
    ∀ h : ℕ, 0 < h → ∀ p : Fin N → ℝ, ramseyWeighting p →
      (∀ z, p z ≤ 1 / (12 * (h : ℝ))) →
        ∃ S : Finset (Fin N), S.card = h ∧ (∀ z ∈ S, 0 < p z) ∧
          ramseyScattered T p (12 * (h : ℝ)) S

def ramseyLemmaThreeThree : Prop :=
  ∀ (N n : ℕ) (T : Fin N → Fin N → Prop), ramseyIsTournament T →
    ∀ h : Fin n → ℕ, (∀ i, 0 < h i) → 13 * Finset.univ.sum h ≤ N →
      ∃ (p : Fin n → Fin N → ℝ) (S : Fin n → Finset (Fin N)),
        (∀ i, ramseyWeighting (p i) ∧ (S i).card = h i ∧ (∀ z ∈ S i, 0 < p i z)) ∧
        (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
        (∀ z, Finset.univ.sum (fun i => 12 * (h i : ℝ) * p i z) ≤ 1) ∧
        (∀ i j, i < j → ∀ x ∈ S i, ∀ y ∈ S j, ramseyScore T (p i) y ≤ ramseyScore T (p i) x) ∧
        (∀ i, ramseyScattered T (p i) (12 * (h i : ℝ)) (S i))

def ramseyCandidateSlots {n m N : ℕ} (src dst : Fin m → Fin n)
    (C : Fin n → Finset (Fin N)) (i : Fin n) : Finset (Fin m × Fin N) :=
  Finset.univ.filter fun a => src a.1 = i ∧ a.2 ∈ C (dst a.1)

def ramseyCandidateGood {m N : ℕ} (T : Fin N → Fin N → Prop)
    (p : Fin N → ℝ) (L : ℝ) (Y : Finset (Fin m × Fin N)) (x : Fin N) : Prop :=
  ∀ F ⊆ Y, (F.card : ℝ) ≤ L / 4 *
    ramseyWeightOf p (fun z => ∃ a ∈ F, T x z ∧ T z a.2)

noncomputable def ramseyBadCandidates {m N : ℕ} (T : Fin N → Fin N → Prop)
    (p : Fin N → ℝ) (L : ℝ) (Y : Finset (Fin m × Fin N)) (S : Finset (Fin N)) :
    Finset (Fin N) := by
  classical
  exact S.filter fun x => ¬ ramseyCandidateGood T p L Y x

def ramseyClaimFourOne : Prop :=
  ∀ (n m N : ℕ) (T : Fin N → Fin N → Prop), ramseyIsTournament T →
    ∀ (src dst : Fin m → Fin n), (∀ arc, src arc < dst arc) →
      ∀ (i : Fin n) (S : Finset (Fin N)) (C : Fin n → Finset (Fin N))
        (p : Fin N → ℝ),
        (∀ j, i < j → (C j).card = 2 ∧ Disjoint S (C j)) →
        ramseyWeighting p →
        let r := (Finset.univ.filter (fun a => src a = i)).card
        let L := 12 * ((42 * r + 2 : ℕ) : ℝ)
        S.card = 42 * r + 2 →
        (∀ z, p z ≤ 1 / L) →
        ramseyScattered T p L S →
        (∀ j, i < j → ∀ x ∈ S, ∀ y ∈ C j, ramseyScore T p y ≤ ramseyScore T p x) →
        (ramseyBadCandidates T p L (ramseyCandidateSlots src dst C i) S).card ≤ 42 * r

noncomputable def ramseyHallFixtures {n m N : ℕ} (src dst : Fin m → Fin n)
    (C : Fin n → Finset (Fin N)) : Finset (Sum (Fin n) (Fin m × Fin N × Fin N)) := by
  classical
  exact Finset.univ.filter fun w =>
    match w with
    | Sum.inl _ => True
    | Sum.inr (a, x, y) => x ∈ C (src a) ∧ y ∈ C (dst a)

def ramseyHallNeighbor {n m N : ℕ} (T : Fin N → Fin N → Prop)
    (C : Fin n → Finset (Fin N)) (w : Sum (Fin n) (Fin m × Fin N × Fin N))
    (z : Fin N) : Prop :=
  match w with
  | Sum.inl i => z ∈ C i
  | Sum.inr (_, x, y) => T x z ∧ T z y

noncomputable def ramseyHallNeighborhood {n m N : ℕ} (T : Fin N → Fin N → Prop)
    (C : Fin n → Finset (Fin N)) (Q : Finset (Sum (Fin n) (Fin m × Fin N × Fin N))) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun z => ∃ w ∈ Q, ramseyHallNeighbor T C w z

def ramseyClaimFourTwo : Prop :=
  ∀ (n m N : ℕ) (T : Fin N → Fin N → Prop), ramseyIsTournament T →
    ∀ (src dst : Fin m → Fin n), (∀ arc, src arc < dst arc) →
      ∀ (C : Fin n → Finset (Fin N)) (p : Fin n → Fin N → ℝ),
        (∀ i, (C i).card = 2 ∧ ramseyWeighting (p i)) →
        (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
        let L := fun i => 12 * ((42 * (Finset.univ.filter (fun a => src a = i)).card + 2 : ℕ) : ℝ)
        (∀ z, Finset.univ.sum (fun i => L i * p i z) ≤ 1) →
        (∀ i, ∀ x ∈ C i, ramseyCandidateGood T (p i) (L i)
          (ramseyCandidateSlots src dst C i) x) →
        ∀ Q ⊆ ramseyHallFixtures src dst C, Q.card ≤ (ramseyHallNeighborhood T C Q).card

theorem ramsey_weight_eq {N : ℕ} (p : Fin N → ℝ) (V : Fin N → Prop) [DecidablePred V] :
    ramseyWeightOf p V = ∑ z, if V z then p z else 0 := by
  classical
  rw [ramseyWeightOf, Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => by congr

theorem ramsey_ball_pair {N : ℕ} {T : Fin N → Fin N → Prop} (hT : ramseyIsTournament T)
    (χ : Fin N → Fin N → ℝ) (s : Fin N → ℝ) (y : Fin N)
    (hχ : ∀ x z, χ x z = by classical exact if (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z) then 1 else 0)
    (hs : ∀ z, s z = by classical exact if T y z then 1 else -1) (x z : Fin N) :
    (1 + s x * s z) / 2 - (if x = z then 1 else 0) ≤ χ x z + χ z x := by
  classical
  rw [hχ, hχ, hs, hs]
  by_cases hxz : x = z
  · subst hxz
    by_cases h1 : T y x <;> by_cases h2 : T x x <;> simp [h1, h2]
  · have h := hT.2 x z hxz
    by_cases h1 : T y x <;> by_cases h2 : T y z <;> by_cases h3 : T x z <;>
      by_cases h4 : T z x <;> simp_all

theorem ramsey_two_one : ramseyLemmaTwoOne := by
  classical
  intro N T hT L hL p hp hcap y ρ hρ
  obtain ⟨χ, hχ⟩ : ∃ χ : Fin N → Fin N → ℝ, ∀ x z, χ x z =
    if (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z) then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin N → ℝ, ∀ z, s z = if T y z then 1 else -1 := ⟨_, fun _ => rfl⟩
  have hp0 : ∀ z, 0 ≤ p z := fun z => (hp.1 z).1
  have hχ0 : ∀ x z, 0 ≤ χ x z := fun x z => by
    rw [hχ]
    split_ifs <;> norm_num
  obtain ⟨B, hB⟩ : ∃ B, B = ramseyBall T p y ρ := ⟨_, rfl⟩
  rw [← hB]
  have hdist : ∀ x ∈ B, ∑ z ∈ B, p z * χ x z ≤ ρ := by
    intro x hx
    have hx' : ramseyDistance T p x y ≤ ρ := by
      rw [hB] at hx
      simpa [ramseyBall] using hx
    refine le_trans ?_ hx'
    have e : ramseyDistance T p x y = ∑ z, p z * χ x z := by
      simp only [ramseyDistance, ramseyWeightOf, hχ, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ => by congr
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun z _ _ => mul_nonneg (hp0 z) (hχ0 x z)
  obtain ⟨W, hW⟩ : ∃ W, W = B.sum p := ⟨_, rfl⟩
  rw [← hW]
  have hW0 : 0 ≤ W := hW ▸ Finset.sum_nonneg fun z _ => hp0 z
  have hS : ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ x z ≤ ρ * W := by
    rw [hW, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have h := mul_le_mul_of_nonneg_left (hdist x hx) (hp0 x)
    rw [Finset.mul_sum] at h
    calc ∑ z ∈ B, p x * p z * χ x z = ∑ z ∈ B, p x * (p z * χ x z) :=
          Finset.sum_congr rfl fun z _ => by ring
      _ ≤ p x * ρ := h
      _ = ρ * p x := by ring
  have hswap : ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ z x = ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ x z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have hlow : ∑ x ∈ B, ∑ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) ≤
      ∑ x ∈ B, ∑ z ∈ B, p x * p z * (χ x z + χ z x) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp0 x) (hp0 z))
    exact ramsey_ball_pair hT χ s y (fun x z => by rw [hχ]) (fun z => by rw [hs]) x z
  have hright : ∑ x ∈ B, ∑ z ∈ B, p x * p z * (χ x z + χ z x) ≤ 2 * (ρ * W) := by
    have e : ∑ x ∈ B, ∑ z ∈ B, p x * p z * (χ x z + χ z x) =
        ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ x z + ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ z x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e, hswap]
    linarith
  have hleft : ∑ x ∈ B, ∑ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) =
      (W ^ 2 + (∑ x ∈ B, p x * s x) ^ 2) / 2 - ∑ x ∈ B, p x ^ 2 := by
    have e1 : ∀ x ∈ B, ∑ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) =
        p x * W / 2 + p x * s x * (∑ z ∈ B, p z * s z) / 2 - p x ^ 2 := by
      intro x hx
      have e2 : ∀ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) =
          p x / 2 * p z + p x * s x / 2 * (p z * s z) - (if x = z then p x * p z else 0) := by
        intro z _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left hx, ← hW]
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, ← hW]
    ring
  have hsq : ∑ x ∈ B, p x ^ 2 ≤ 1 / L * W := by
    rw [hW, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hcap x) (hp0 x)
  have hfin : W ^ 2 / 2 ≤ W * (2 * ρ + 1 / L) := by
    have := sq_nonneg (∑ x ∈ B, p x * s x)
    nlinarith [hlow, hright, hleft, hsq]
  have e3 : 2 / L = 2 * (1 / L) := by ring
  have hL' : 0 < 1 / L := by positivity
  rcases hW0.eq_or_lt with h | h
  · rw [← h, e3]
    positivity
  · rw [e3]
    nlinarith

theorem ramsey_two_two : ramseyLemmaTwoTwo := by
  classical
  intro N T hT L hL p hp hcap x y hxy hscore
  have hp0 : ∀ z, 0 ≤ p z := fun z => (hp.1 z).1
  have key : ∀ V : Fin N → Prop, ramseyWeightOf p V = ∑ z, if V z then p z else 0 := by
    intro V
    rw [ramseyWeightOf, Finset.sum_filter]
  have hin : ∀ w, ∑ z, (if T z w then p z else 0) =
      ∑ z, p z - ∑ z, (if T w z then p z else 0) - p w := by
    intro w
    have e : ∀ z, (if T z w then p z else 0) =
        p z - (if T w z then p z else 0) - (if z = w then p z else 0) := by
      intro z
      by_cases hzw : z = w
      · subst hzw
        simp [hT.1 z]
      · have h := hT.2 z w hzw
        by_cases h1 : T z w <;> by_cases h2 : T w z <;> simp_all
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp
  have hdist : ramseyDistance T p x y = 2 * ramseyWeightOf p (fun z => T x z ∧ T z y) +
      2 * (if T x y then p y else 0) + (∑ z, (if T y z then p z else 0) -
        ∑ z, (if T x z then p z else 0)) := by
    have d1 : ramseyDistance T p x y =
        ∑ z, (if (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z) then p z else 0) := by
      rw [ramseyDistance, key]
      exact Finset.sum_congr rfl fun z _ => by congr
    have d2 : ramseyWeightOf p (fun z => T x z ∧ T z y) =
        ∑ z, (if T x z ∧ T z y then p z else 0) := by
      rw [key]
      exact Finset.sum_congr rfl fun z _ => by congr
    rw [d1, d2]
    have e : ∀ z, (if (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z) then p z else 0) =
        2 * (if T x z ∧ T z y then p z else 0) + 2 * (if z = y then (if T x y then p y else 0) else 0) +
          ((if T y z then p z else 0) - (if T x z then p z else 0)) := by
      intro z
      by_cases hzy : z = y
      · subst hzy
        have h := hT.1 z
        by_cases h1 : T x z <;> simp [h, h1]
        ring
      · have h := hT.2 z y hzy
        by_cases h1 : T z y <;> by_cases h2 : T y z <;> by_cases h3 : T x z <;> simp_all
        all_goals ring
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  have hs : ∀ w, ramseyScore T p w = 2 * ∑ z, (if T w z then p z else 0) - 1 + p w := by
    intro w
    rw [ramseyScore, key, key, hin, hp.2]
    ring
  rw [hs, hs] at hscore
  have hpy : (if T x y then p y else 0) ≤ p y := by
    split_ifs
    · exact le_rfl
    · exact hp0 y
  have h1 := hcap x
  have h2 := hcap y
  have e3 : 2 / L = 2 * (1 / L) := by ring
  rw [hdist, e3]
  linarith

theorem ramsey_score_eq {N : ℕ} (T : Fin N → Fin N → Prop) [DecidableRel T]
    (p : Fin N → ℝ) (x : Fin N) :
    ramseyScore T p x = ∑ z, ((if T x z then 1 else 0) - (if T z x then 1 else 0)) * p z := by
  rw [ramseyScore, ramsey_weight_eq, ramsey_weight_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

theorem ramsey_skew {N : ℕ} (M : Fin N → Fin N → ℝ) (hM : ∀ x y, M x y = -M y x)
    (p : Fin N → ℝ) : ∑ x, p x * ∑ y, M x y * p y = 0 := by
  have h : ∑ x, p x * ∑ y, M x y * p y = -∑ x, p x * ∑ y, M x y * p y := by
    calc ∑ x, p x * ∑ y, M x y * p y = ∑ x, ∑ y, p x * (M x y * p y) :=
          Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ = ∑ y, ∑ x, p x * (M x y * p y) := Finset.sum_comm
      _ = ∑ y, -(p y * ∑ x, M y x * p x) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hM x y]
          ring
      _ = -∑ x, p x * ∑ y, M x y * p y := Finset.sum_neg_distrib _
  linarith

theorem ramsey_saddle {N : ℕ} (M : Fin N → Fin N → ℝ) (hM : ∀ x y, M x y = -M y x)
    (S : Set (Fin N → ℝ)) (hne : S.Nonempty) (hc : IsCompact S) (hv : Convex ℝ S) :
    ∃ p ∈ S, ∀ q ∈ S, ∑ x, q x * ∑ y, M x y * p y ≤ 0 := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin N → ℝ) → (Fin N → ℝ) → ℝ,
      ∀ p q, g p q = ∑ x, q x * ∑ y, M x y * p y := ⟨_, fun _ _ => rfl⟩
  have hcp : ∀ q, Continuous fun p => g p q := fun q => by
    simp only [hg]
    fun_prop
  have hcq : ∀ p, Continuous fun q => g p q := fun p => by
    simp only [hg]
    fun_prop
  have haddp : ∀ a b : ℝ, ∀ p p' q, g (a • p + b • p') q = a * g p q + b * g p' q := by
    intro a b p p' q
    simp only [hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have haddq : ∀ a b : ℝ, ∀ p q q', g p (a • q + b • q') = a * g p q + b * g p q' := by
    intro a b p q q'
    simp only [hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hqc : ∀ q ∈ S, QuasiconvexOn ℝ S fun p => g p q := fun q _ =>
    ConvexOn.quasiconvexOn ⟨hv, fun p _ p' _ a b _ _ _ => by
      simp only [smul_eq_mul]
      exact (haddp a b p p' q).le⟩
  have hqv : ∀ p ∈ S, QuasiconcaveOn ℝ S fun q => g p q := fun p _ =>
    ConcaveOn.quasiconcaveOn ⟨hv, fun q _ q' _ a b _ _ _ => by
      simp only [smul_eq_mul]
      exact (haddq a b p q q').ge⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn hne hv hc
    (fun q _ => (hcp q).lowerSemicontinuous.lowerSemicontinuousOn S) hqc hv hne hc
    (fun p _ => (hcq p).upperSemicontinuous.upperSemicontinuousOn S) hqv
  refine ⟨a, ha, fun q hq => ?_⟩
  have h := hab b hb q hq
  have h0 : g b b = 0 := by
    rw [hg]
    exact ramsey_skew M hM b
  rw [← hg]
  exact h.trans h0.le

theorem ramsey_two_four : ramseyLemmaTwoFour := by
  classical
  intro N T hT f hf L hL hLf
  obtain ⟨S, hS⟩ : ∃ S : Set (Fin N → ℝ), ∀ p, p ∈ S ↔
      (∀ z, 0 ≤ p z) ∧ (∀ z, L * p z ≤ f z) ∧ ∑ z, p z = 1 := ⟨{p | _}, fun _ => Iff.rfl⟩
  have hF : 0 < ∑ z, f z := hL.trans_le hLf
  have hne : S.Nonempty := by
    refine ⟨fun z => f z / ∑ w, f w, (hS _).2 ⟨fun z => div_nonneg (hf z).1 hF.le, fun z => ?_, ?_⟩⟩
    · rw [← mul_div_assoc, div_le_iff₀ hF, mul_comm]
      exact mul_le_mul_of_nonneg_left hLf (hf z).1
    · rw [← Finset.sum_div, div_self hF.ne']
  have hv : Convex ℝ S := by
    intro p hp q hq a b ha hb hab
    rw [hS] at hp hq ⊢
    refine ⟨fun z => ?_, fun z => ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha (hp.1 z)) (mul_nonneg hb (hq.1 z))
    · have h1 := mul_le_mul_of_nonneg_left (hp.2.1 z) ha
      have h2 := mul_le_mul_of_nonneg_left (hq.2.1 z) hb
      calc L * (a • p + b • q) z = a * (L * p z) + b * (L * q z) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
        _ ≤ a * f z + b * f z := add_le_add h1 h2
        _ = f z := by rw [← add_mul, hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2.2, hq.2.2]
      linarith
  have hle1 : ∀ p ∈ S, ∀ z, p z ≤ 1 := by
    intro p hp z
    rw [hS] at hp
    rw [← hp.2.2]
    exact Finset.single_le_sum (fun w _ => hp.1 w) (Finset.mem_univ z)
  have hc : IsCompact S := by
    refine (isCompact_univ_pi fun _ : Fin N => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ fun p hp z _ => ⟨((hS p).1 hp).1 z, hle1 p hp z⟩
    have e : S = (⋂ z, {p | 0 ≤ p z}) ∩ ((⋂ z, {p | L * p z ≤ f z}) ∩ {p | ∑ z, p z = 1}) := by
      ext p
      simp [hS]
    rw [e]
    refine (isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)).inter
      ((isClosed_iInter fun z => isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
  obtain ⟨p, hp, hpq⟩ := ramsey_saddle
    (fun x y => (if T x y then (1 : ℝ) else 0) - (if T y x then 1 else 0))
    (fun x y => by ring) S hne hc hv
  have hp' := (hS p).1 hp
  refine ⟨p, ⟨fun z => ⟨hp'.1 z, hle1 p hp z⟩, hp'.2.2⟩, hp'.2.1, fun x y hx hy => ?_⟩
  by_cases hxy : x = y
  · rw [hxy]
  simp only [← ramsey_score_eq] at hpq
  have h0 : ∑ z, p z * ramseyScore T p z = 0 := by
    simp only [ramsey_score_eq]
    exact ramsey_skew _ (fun x y => by ring) p
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, ε ≤ p x ∧ L * (p y + ε) ≤ f y := by
    refine ⟨min (p x) ((f y - L * p y) / L), lt_min hx (div_pos (sub_pos.2 hy) hL),
      min_le_left _ _, ?_⟩
    have h := mul_le_mul_of_nonneg_left (min_le_right (p x) ((f y - L * p y) / L)) hL.le
    rw [mul_div_cancel₀ _ hL.ne'] at h
    rw [mul_add]
    linarith
  obtain ⟨q, hq⟩ : ∃ q : Fin N → ℝ, ∀ z, q z =
      p z - (if z = x then ε else 0) + (if z = y then ε else 0) := ⟨_, fun _ => rfl⟩
  have hqS : q ∈ S := by
    refine (hS q).2 ⟨fun z => ?_, fun z => ?_, ?_⟩
    · rw [hq]
      have := hp'.1 z
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) hxy
      · rw [h1]
        linarith
      · linarith
      · linarith
    · rw [hq]
      have := hp'.2.1 z
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) hxy
      · nlinarith
      · rw [h2]
        linarith
      · linarith
    · simp only [hq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp [hp'.2.2]
  have h := hpq q hqS
  have e : ∑ z, q z * ramseyScore T p z = ε * (ramseyScore T p y - ramseyScore T p x) := by
    have e1 : ∀ z, q z * ramseyScore T p z = p z * ramseyScore T p z -
        (if z = x then ε * ramseyScore T p z else 0) +
        (if z = y then ε * ramseyScore T p z else 0) := by
      intro z
      rw [hq]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun z _ => e1 z, Finset.sum_add_distrib, Finset.sum_sub_distrib, h0]
    simp
    ring
  rw [e] at h
  by_contra hlt
  push Not at hlt
  have := mul_pos hε (sub_pos.2 hlt)
  linarith

theorem ramsey_greedy {ι : Type*} [DecidableEq ι] (s : ι → ℕ) (R : ι → ι → Prop)
    (hsymm : ∀ a b, R a b → R b a) (hrefl : ∀ a, R a a) (X : Finset ι) :
    ∃ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ R a b) ∧
      ∀ k ∈ X, ∃ l ∈ K, s k ≤ s l ∧ R k l := by
  refine Finset.induction_on_min_value s X ⟨∅, Finset.Subset.refl _, by simp, by simp⟩ ?_
  · intro a X _ hmin ih
    obtain ⟨K, hKX, hK, hcov⟩ := ih
    by_cases h : ∃ l ∈ K, R a l
    · obtain ⟨l, hl, hal⟩ := h
      refine ⟨K, hKX.trans (Finset.subset_insert _ _), hK, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact ⟨l, hl, hmin l (hKX hl), hal⟩
      · exact hcov k hk
    · refine ⟨insert a K, Finset.insert_subset_insert a hKX, ?_, fun k hk => ?_⟩
      · intro b hb c hc hbc hR
        rcases Finset.mem_insert.1 hb with rfl | hb' <;> rcases Finset.mem_insert.1 hc with rfl | hc'
        · exact hbc rfl
        · exact h ⟨c, hc', hR⟩
        · exact h ⟨b, hb', hsymm _ _ hR⟩
        · exact hK b hb' c hc' hbc hR
      · rcases Finset.mem_insert.1 hk with rfl | hk
        · exact ⟨k, Finset.mem_insert_self _ _, le_rfl, hrefl k⟩
        · obtain ⟨l, hl, h1⟩ := hcov k hk
          exact ⟨l, Finset.mem_insert_of_mem hl, h1⟩

theorem ramsey_weight_mono {N : ℕ} {p : Fin N → ℝ} (hp : ∀ z, 0 ≤ p z) {V W : Fin N → Prop}
    (h : ∀ z, V z → W z) : ramseyWeightOf p V ≤ ramseyWeightOf p W := by
  classical
  rw [ramseyWeightOf, ramseyWeightOf]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hp z
  rw [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, h z hz.2⟩

theorem ramsey_weight_nonneg {N : ℕ} {p : Fin N → ℝ} (hp : ∀ z, 0 ≤ p z) (V : Fin N → Prop) :
    0 ≤ ramseyWeightOf p V := by
  classical
  rw [ramseyWeightOf]
  exact Finset.sum_nonneg fun z _ => hp z

theorem ramsey_dist_self {N : ℕ} (T : Fin N → Fin N → Prop) (p : Fin N → ℝ) (x : Fin N) :
    ramseyDistance T p x x = 0 := by
  classical
  rw [ramseyDistance, ramsey_weight_eq]
  simp

theorem ramsey_dist_comm {N : ℕ} (T : Fin N → Fin N → Prop) (p : Fin N → ℝ) (x y : Fin N) :
    ramseyDistance T p x y = ramseyDistance T p y x := by
  rw [ramseyDistance, ramseyDistance]
  congr 1
  funext z
  exact propext or_comm

theorem ramsey_dist_triangle {N : ℕ} (T : Fin N → Fin N → Prop) {p : Fin N → ℝ}
    (hp : ∀ z, 0 ≤ p z) (x y w : Fin N) :
    ramseyDistance T p x y ≤ ramseyDistance T p x w + ramseyDistance T p w y := by
  classical
  rw [ramseyDistance, ramseyDistance, ramseyDistance, ramsey_weight_eq, ramsey_weight_eq,
    ramsey_weight_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have := hp z
  by_cases h1 : T x z <;> by_cases h2 : T y z <;> by_cases h3 : T w z <;> simp [h1, h2, h3, this]

theorem ramsey_mem_ball {N : ℕ} {T : Fin N → Fin N → Prop} {p : Fin N → ℝ} {y x : Fin N}
    {r : ℝ} : x ∈ ramseyBall T p y r ↔ ramseyDistance T p x y ≤ r := by
  classical
  rw [ramseyBall]
  simp

theorem ramsey_three_two : ramseyLemmaThreeTwo := by
  classical
  intro N T hT h hh p hp hcap
  have hp0 : ∀ z, 0 ≤ p z := fun z => (hp.1 z).1
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 12 * (h : ℝ) := ⟨_, rfl⟩
  rw [← hL] at hcap ⊢
  have hL0 : 0 < L := by rw [hL]; positivity
  suffices H : ∀ k ≤ h, ∃ S : Finset (Fin N), S.card = k ∧ (∀ z ∈ S, 0 < p z) ∧
      ramseyScattered T p L S from H h le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨∅, rfl, by simp, fun y t => by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, hSk, hSp, hS⟩ := ih (by omega)
    obtain ⟨B, hB⟩ : ∃ B : Fin N × ℕ → Finset (Fin N),
        ∀ a, B a = ramseyBall T p a.1 ((a.2 : ℝ) / L) := ⟨_, fun _ => rfl⟩
    obtain ⟨X, hX⟩ : ∃ X : Finset (Fin N × ℕ), ∀ a, a ∈ X ↔ (S ∩ B a).card = a.2 + 1 := by
      refine ⟨(Finset.univ ×ˢ Finset.range k).filter fun a => (S ∩ B a).card = a.2 + 1,
        fun a => ?_⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨fun h => h.2, fun h => ⟨⟨Finset.mem_univ _, ?_⟩, h⟩⟩
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := B a))
      omega
    have hself : ∀ a : Fin N × ℕ, a.1 ∈ B a := fun a => by
      rw [hB, ramsey_mem_ball, ramsey_dist_self]
      positivity
    obtain ⟨K, hKX, hK, hcov⟩ := ramsey_greedy (fun a : Fin N × ℕ => a.2)
      (fun a b => ∃ w, w ∈ B a ∧ w ∈ B b) (fun a b ⟨w, h1, h2⟩ => ⟨w, h2, h1⟩)
      (fun a => ⟨a.1, hself a, hself a⟩) X
    have hcount : ∑ a ∈ K, (a.2 + 1) ≤ k := by
      rw [← hSk]
      calc ∑ a ∈ K, (a.2 + 1) = ∑ a ∈ K, (S ∩ B a).card :=
            Finset.sum_congr rfl fun a ha => ((hX a).1 (hKX ha)).symm
        _ = (K.biUnion fun a => S ∩ B a).card := by
            rw [Finset.card_biUnion]
            intro a ha b hb hab
            refine Finset.disjoint_left.2 fun w hw1 hw2 => ?_
            exact hK a ha b hb hab ⟨w, (Finset.mem_inter.1 hw1).2, (Finset.mem_inter.1 hw2).2⟩
        _ ≤ S.card := Finset.card_le_card fun w hw => by
            obtain ⟨a, _, hw⟩ := Finset.mem_biUnion.1 hw
            exact (Finset.mem_inter.1 hw).1
    obtain ⟨z, hz, hzX⟩ : ∃ z, 0 < p z ∧ ∀ a ∈ X, z ∉ B a := by
      by_contra hcon
      push Not at hcon
      have hball : ∀ a : Fin N × ℕ, ∑ z, (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L))
          then p z else 0) ≤ 12 / L * ((a.2 + 1 : ℕ) : ℝ) := by
        intro a
        have h1 := ramsey_two_one N T hT L hL0 p hp hcap a.1 (3 * ((a.2 : ℝ) / L)) (by positivity)
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        refine h1.trans ?_
        have e : 12 / L * ((a.2 + 1 : ℕ) : ℝ) =
            4 * (3 * ((a.2 : ℝ) / L)) + 2 / L + 10 * (1 / L) := by
          push_cast
          ring
        rw [e]
        have : 0 < 1 / L := by positivity
        linarith
      have h1 : (1 : ℝ) ≤ 12 / L * k := by
        calc (1 : ℝ) = ∑ z, p z := hp.2.symm
          _ ≤ ∑ z, ∑ a ∈ K, (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L)) then p z else 0) := by
              refine Finset.sum_le_sum fun z _ => ?_
              have hnn : ∀ a ∈ K, 0 ≤ (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L))
                  then p z else 0) := fun a _ => by
                split_ifs
                · exact hp0 z
                · exact le_rfl
              rcases (hp0 z).eq_or_lt with h0 | h0
              · rw [← h0] at hnn ⊢
                exact Finset.sum_nonneg hnn
              · obtain ⟨b, hb, hzb⟩ := hcon z h0
                obtain ⟨a, ha, hba, w, hwb, hwa⟩ := hcov b hb
                have hza : z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L)) := by
                  rw [hB, ramsey_mem_ball] at hzb hwb hwa
                  rw [ramsey_mem_ball]
                  have t1 := ramsey_dist_triangle T hp0 z a.1 w
                  have t2 := ramsey_dist_triangle T hp0 z w b.1
                  rw [ramsey_dist_comm T p b.1 w] at t2
                  have hba' : (b.2 : ℝ) / L ≤ (a.2 : ℝ) / L :=
                    div_le_div_of_nonneg_right (by exact_mod_cast hba) hL0.le
                  linarith
                calc p z = (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L)) then p z else 0) :=
                      (ite_eq_left hza).symm
                  _ ≤ _ := Finset.single_le_sum hnn ha
          _ = ∑ a ∈ K, ∑ z, (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L)) then p z else 0) :=
              Finset.sum_comm
          _ ≤ ∑ a ∈ K, 12 / L * ((a.2 + 1 : ℕ) : ℝ) := Finset.sum_le_sum fun a _ => hball a
          _ = 12 / L * ((∑ a ∈ K, (a.2 + 1) : ℕ) : ℝ) := by
              rw [← Finset.mul_sum, Nat.cast_sum]
          _ ≤ 12 / L * k := by
              refine mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ hL0, hL] at h1
      have h2 : (k : ℝ) + 1 ≤ h := by exact_mod_cast hk
      linarith
    have hzS : z ∉ S := by
      intro hzS
      refine hzX (z, 0) ((hX _).2 ?_) (hself (z, 0))
      refine le_antisymm ?_ ?_
      · have := hS z 0
        rw [hB]
        exact this
      · exact Finset.card_pos.2 ⟨z, Finset.mem_inter.2 ⟨hzS, hself (z, 0)⟩⟩
    refine ⟨insert z S, by rw [Finset.card_insert_of_notMem hzS, hSk], fun w hw => ?_,
      fun y t => ?_⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hz
      · exact hSp w hw
    · have h1 := hS y t
      by_cases hzb : z ∈ ramseyBall T p y ((t : ℝ) / L)
      · have h2 : (S ∩ ramseyBall T p y ((t : ℝ) / L)).card ≠ t + 1 := fun h2 =>
          hzX (y, t) ((hX _).2 (by rw [hB]; exact h2)) (by rw [hB]; exact hzb)
        rw [Finset.insert_inter_of_mem hzb]
        have := Finset.card_insert_le z (S ∩ ramseyBall T p y ((t : ℝ) / L))
        omega
      · rw [Finset.insert_inter_of_notMem hzb]
        exact h1

theorem ramsey_alloc {N : ℕ} (T : Fin N → Fin N → Prop) (hT : ramseyIsTournament T) (n : ℕ) :
    ∀ h : Fin n → ℕ, (∀ i, 0 < h i) → ∀ f : Fin N → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
      13 * ((∑ i, h i : ℕ) : ℝ) ≤ ∑ z, f z →
      ∃ (p : Fin n → Fin N → ℝ) (S : Fin n → Finset (Fin N)),
        (∀ i, ramseyWeighting (p i) ∧ (S i).card = h i ∧ (∀ z ∈ S i, 0 < p i z)) ∧
        (∀ i j, i < j → Disjoint (S i) (S j)) ∧
        (∀ z, ∑ i, 12 * (h i : ℝ) * p i z ≤ f z) ∧
        (∀ i j, i < j → ∀ x ∈ S i, ∀ y ∈ S j, ramseyScore T (p i) y ≤ ramseyScore T (p i) x) ∧
        (∀ i, ramseyScattered T (p i) (12 * (h i : ℝ)) (S i)) := by
  classical
  induction n with
  | zero =>
    intro h _ f hf _
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun z => by simpa using (hf z).1, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro h hh f hf hsum
    have hh0 : (0 : ℝ) < h 0 := by exact_mod_cast hh 0
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 12 * (h 0 : ℝ) := ⟨_, rfl⟩
    have hL0 : 0 < L := by rw [hL]; positivity
    rw [Fin.sum_univ_succ, Nat.cast_add] at hsum
    have hrest : (0 : ℝ) ≤ ((∑ i : Fin n, h i.succ : ℕ) : ℝ) := Nat.cast_nonneg _
    obtain ⟨q, hq, hqf, hqs⟩ := ramsey_two_four N T hT f hf L hL0 (by rw [hL]; linarith)
    have hq0 : ∀ z, 0 ≤ q z := fun z => (hq.1 z).1
    obtain ⟨S₀, hSc, hSp, hSs⟩ := ramsey_three_two N T hT (h 0) (hh 0) q hq fun z => by
      rw [← hL, le_div_iff₀ hL0, mul_comm]
      exact (hqf z).trans (hf z).2
    obtain ⟨g, hg⟩ : ∃ g : Fin N → ℝ, ∀ z, g z = if z ∈ S₀ then 0 else f z - L * q z :=
      ⟨_, fun _ => rfl⟩
    have hgle : ∀ z, L * q z + g z ≤ f z := fun z => by
      rw [hg]
      have := hqf z
      split_ifs <;> linarith
    have hg0 : ∀ z, 0 ≤ g z := fun z => by
      rw [hg]
      have := hqf z
      split_ifs
      · exact le_rfl
      · linarith
    have hgsum : 13 * ((∑ i : Fin n, h i.succ : ℕ) : ℝ) ≤ ∑ z, g z := by
      have h1 : ∑ z, f z ≤ ∑ z, (g z + L * q z + if z ∈ S₀ then 1 else 0) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [hg]
        have h2 := (hf z).2
        have h3 := mul_nonneg hL0.le (hq0 z)
        split_ifs <;> linarith
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hq.2,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hSc, nsmul_eq_mul, hL] at h1
      linarith
    obtain ⟨p, S, h1, h2, h3, h4, h5⟩ := ih (fun i => h i.succ) (fun i => hh i.succ) g
      (fun z => ⟨hg0 z, by
        have := hgle z
        have := mul_nonneg hL0.le (hq0 z)
        linarith [(hf z).2]⟩) hgsum
    have hpos : ∀ j, ∀ y ∈ S j, 0 < g y := by
      intro j y hy
      have e1 : 0 < 12 * (h j.succ : ℝ) * p j y := by
        have := (h1 j).2.2 y hy
        have : (0 : ℝ) < h j.succ := by exact_mod_cast hh j.succ
        positivity
      refine e1.trans_le (le_trans ?_ (h3 y))
      refine Finset.single_le_sum (f := fun i : Fin n => 12 * (h i.succ : ℝ) * p i y)
        (fun i _ => ?_) (Finset.mem_univ j)
      have := ((h1 i).1.1 y).1
      positivity
    have hout : ∀ j, ∀ y ∈ S j, y ∉ S₀ := fun j y hy hy0 => by
      have := hpos j y hy
      rw [hg, ite_eq_left hy0] at this
      exact lt_irrefl _ this
    refine ⟨Fin.cons q p, Fin.cons S₀ S, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact ⟨hq, hSc, hSp⟩
      · exact h1 i
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => absurd h (lt_irrefl _)
      · exact fun _ => Finset.disjoint_left.2 fun y hy hy' => hout j y hy' hy
      · exact fun h => absurd h (Fin.not_lt_zero _)
      · exact fun h => h2 i j (Fin.succ_lt_succ_iff.1 h)
    · intro z
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hL]
      linarith [h3 z, hgle z]
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => absurd h (lt_irrefl _)
      · intro _ x hx y hy
        refine hqs x y (hSp x hx) ?_
        have := hpos j y hy
        rw [hg, ite_eq_right (hout j y hy)] at this
        linarith
      · exact fun h => absurd h (Fin.not_lt_zero _)
      · exact fun h => h4 i j (Fin.succ_lt_succ_iff.1 h)
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hSs
      · exact h5 i

theorem ramsey_three_three : ramseyLemmaThreeThree := by
  intro N n T hT h hh hN
  obtain ⟨p, S, h1, h2, h3, h4, h5⟩ := ramsey_alloc T hT n h hh (fun _ => 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast hN)
  refine ⟨p, S, h1, fun i j hij => ?_, h3, h4, h5⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact h2 i j h
  · exact (h2 j i h).symm

theorem ramsey_four_one : ramseyClaimFourOne := by
  classical
  intro n m N T hT src dst harc i S C p hC hp r L hS hcap hscat hscore
  have hp0 : ∀ z, 0 ≤ p z := fun z => (hp.1 z).1
  have hL0 : 0 < L := by
    have : (0 : ℝ) < ((42 * r + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    exact mul_pos (by norm_num) this
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ramseyCandidateSlots src dst C i := ⟨_, rfl⟩
  have hYm : ∀ a, a ∈ Y ↔ src a.1 = i ∧ a.2 ∈ C (dst a.1) := fun a => by
    rw [hY]
    simp [ramseyCandidateSlots]
  have hYc : Y.card ≤ r * 2 := by
    refine (Finset.card_le_card (t := (Finset.univ.filter fun a => src a = i).biUnion
      fun a => (C (dst a)).image (Prod.mk a)) fun a ha => ?_).trans
        (Finset.card_biUnion_le_card_mul _ _ 2 fun a ha => ?_)
    · have h := (hYm a).1 ha
      exact Finset.mem_biUnion.2 ⟨a.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩,
        Finset.mem_image.2 ⟨a.2, h.2, rfl⟩⟩
    · have h := (Finset.mem_filter.1 ha).2
      exact Finset.card_image_le.trans (hC _ (h ▸ harc a)).1.le
  rw [← hY]
  obtain ⟨X, hX⟩ : ∃ X, X = ramseyBadCandidates T p L Y S := ⟨_, rfl⟩
  rw [← hX]
  have hXm : ∀ x ∈ X, x ∈ S ∧ ∃ F ⊆ Y,
      L / 4 * ramseyWeightOf p (fun z => ∃ a ∈ F, T x z ∧ T z a.2) < (F.card : ℝ) := by
    intro x hx
    rw [hX, ramseyBadCandidates, Finset.mem_filter] at hx
    refine ⟨hx.1, ?_⟩
    have h := hx.2
    rw [ramseyCandidateGood] at h
    push Not at h
    exact h
  clear_value L r
  choose! F hF using fun x hx => (hXm x hx).2
  obtain ⟨t, ht⟩ : ∃ t : Fin N → ℕ, ∀ x, t x = 8 * (F x).card + 2 := ⟨_, fun _ => rfl⟩
  have hs1 : ∀ x ∈ X, 1 ≤ (F x).card := by
    intro x hx
    have h := (mul_nonneg (by positivity : 0 ≤ L / 4) (ramsey_weight_nonneg hp0 _)).trans_lt
      (hF x hx).2
    exact_mod_cast h
  have hmem : ∀ x ∈ X, ∀ a ∈ F x, a.2 ∈ ramseyBall T p x ((t x : ℝ) / L) := by
    intro x hx a ha
    obtain ⟨hsub, hlt⟩ := hF x hx
    have haY := (hYm a).1 (hsub ha)
    have hij : i < dst a.1 := haY.1 ▸ harc a.1
    have hxS := (hXm x hx).1
    have hne : x ≠ a.2 := fun h => Finset.disjoint_left.1 (hC _ hij).2 hxS (h ▸ haY.2)
    have h1 := ramsey_two_two N T hT L hL0 p hp hcap x a.2 hne (hscore _ hij x hxS a.2 haY.2)
    have h2 : ramseyWeightOf p (fun z => T x z ∧ T z a.2) ≤
        ramseyWeightOf p (fun z => ∃ a ∈ F x, T x z ∧ T z a.2) :=
      ramsey_weight_mono hp0 fun z hz => ⟨a, ha, hz⟩
    have h3 : 2 / L * L = 2 := div_mul_cancel₀ _ hL0.ne'
    have h4 := mul_le_mul_of_nonneg_right (h1.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left h2 zero_le_two) (2 / L))) hL0.le
    rw [add_mul, h3] at h4
    rw [ramsey_mem_ball, ramsey_dist_comm, le_div_iff₀ hL0, ht]
    push_cast
    linarith
  have hself : ∀ x, x ∈ ramseyBall T p x ((t x : ℝ) / L) := fun x => by
    rw [ramsey_mem_ball, ramsey_dist_self]
    positivity
  obtain ⟨K, hKX, hK, hcov⟩ := ramsey_greedy (fun x => (F x).card)
    (fun x y => ∃ w, w ∈ ramseyBall T p x ((t x : ℝ) / L) ∧ w ∈ ramseyBall T p y ((t y : ℝ) / L))
    (fun _ _ ⟨w, h1, h2⟩ => ⟨w, h2, h1⟩) (fun x => ⟨x, hself x, hself x⟩) X
  have hsub : X ⊆ K.biUnion fun y => S ∩ ramseyBall T p y (((2 * t y : ℕ) : ℝ) / L) := by
    intro x hx
    obtain ⟨y, hy, hxy, w, hw1, hw2⟩ := hcov x hx
    refine Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_inter.2 ⟨(hXm x hx).1, ?_⟩⟩
    rw [ramsey_mem_ball] at hw1 hw2 ⊢
    have t1 := ramsey_dist_triangle T hp0 x y w
    rw [ramsey_dist_comm T p x w] at t1
    have h1 : (t x : ℝ) ≤ t y := by
      rw [ht, ht]
      exact_mod_cast (by omega : 8 * (F x).card + 2 ≤ 8 * (F y).card + 2)
    have h2 : (t x : ℝ) / L ≤ t y / L := div_le_div_of_nonneg_right h1 hL0.le
    have e : ((2 * t y : ℕ) : ℝ) / L = t y / L + t y / L := by
      push_cast
      ring
    rw [e]
    linarith
  have hdis : ∑ y ∈ K, (F y).card ≤ Y.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.2 fun y hy => (hF y (hKX hy)).1)
    · intro x hx y hy hxy
      refine Finset.disjoint_left.2 fun a ha hb => ?_
      exact hK x hx y hy hxy ⟨a.2, hmem x (hKX hx) a ha, hmem y (hKX hy) a hb⟩
  calc X.card ≤ ∑ y ∈ K, (S ∩ ramseyBall T p y (((2 * t y : ℕ) : ℝ) / L)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ y ∈ K, 21 * (F y).card := by
        refine Finset.sum_le_sum fun y hy => (hscat y (2 * t y)).trans ?_
        have := hs1 y (hKX hy)
        rw [ht]
        omega
    _ = 21 * ∑ y ∈ K, (F y).card := (Finset.mul_sum _ _ _).symm
    _ ≤ 42 * r := by omega

theorem ramsey_four_two : ramseyClaimFourTwo := by
  classical
  intro n m N T hT src dst harc C p hC hdisj L hcap hgood Q hQ
  have hp0 : ∀ i z, 0 ≤ p i z := fun i z => ((hC i).2.1 z).1
  have hL0 : ∀ i, 0 ≤ L i := fun i => mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  clear_value L
  obtain ⟨U, hU⟩ : ∃ U, U = ramseyHallNeighborhood T C Q := ⟨_, rfl⟩
  rw [← hU]
  have hUm : ∀ z, z ∈ U ↔ ∃ w ∈ Q, ramseyHallNeighbor T C w z := fun z => by
    rw [hU, ramseyHallNeighborhood, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hfix : ∀ a x y, Sum.inr (a, x, y) ∈ Q → x ∈ C (src a) ∧ y ∈ C (dst a) := by
    intro a x y h
    have := hQ h
    rw [ramseyHallFixtures, Finset.mem_filter] at this
    exact this.2
  have h1 : Q.toLeft.card * 2 ≤ U.card := by
    rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl fun i _ => (hC i).1,
      ← Finset.card_biUnion fun i _ j _ hij => hdisj i j hij]
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨i, hi, hz⟩ := Finset.mem_biUnion.1 hz
    exact (hUm z).2 ⟨Sum.inl i, Finset.mem_toLeft.1 hi, hz⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin n → Fin N → Finset (Fin m × Fin N), ∀ i x a,
      a ∈ F i x ↔ src a.1 = i ∧ Sum.inr (a.1, x, a.2) ∈ Q :=
    ⟨fun i x => Finset.univ.filter fun a => src a.1 = i ∧ Sum.inr (a.1, x, a.2) ∈ Q,
      fun i x a => by simp⟩
  have h2 : Q.toRight.card ≤ ∑ i, ∑ x ∈ C i, (F i x).card := by
    have hsub : Q.toRight ⊆ Finset.univ.biUnion fun i => (C i).biUnion fun x =>
        (F i x).image fun a => (a.1, x, a.2) := by
      rintro ⟨a, x, y⟩ h
      have h := Finset.mem_toRight.1 h
      exact Finset.mem_biUnion.2 ⟨src a, Finset.mem_univ _, Finset.mem_biUnion.2
        ⟨x, (hfix a x y h).1, Finset.mem_image.2 ⟨(a, y), (hF _ _ _).2 ⟨rfl, h⟩, rfl⟩⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun i _ => Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun x _ => Finset.card_image_le)
  have h3 : ∀ i, ∀ x ∈ C i, ((F i x).card : ℝ) ≤ L i / 4 * ∑ z ∈ U, p i z := by
    intro i x hx
    refine (hgood i x hx (F i x) fun a ha => ?_).trans ?_
    · have h := (hF i x a).1 ha
      rw [ramseyCandidateSlots, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h.1, (hfix _ _ _ h.2).2⟩
    · refine mul_le_mul_of_nonneg_left ?_ (by linarith [hL0 i])
      rw [ramseyWeightOf]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hp0 i z
      simp only [Finset.mem_filter] at hz
      obtain ⟨_, a, ha, hz⟩ := hz
      exact (hUm z).2 ⟨_, ((hF i x a).1 ha).2, hz⟩
  have h4 : (Q.toRight.card : ℝ) ≤ U.card / 2 := by
    calc (Q.toRight.card : ℝ) ≤ ((∑ i, ∑ x ∈ C i, (F i x).card : ℕ) : ℝ) := by exact_mod_cast h2
      _ = ∑ i, ∑ x ∈ C i, ((F i x).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ i, ∑ _x ∈ C i, L i / 4 * ∑ z ∈ U, p i z :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x hx => h3 i x hx
      _ = ∑ i, ∑ z ∈ U, L i * p i z / 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_const, (hC i).1, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
          push_cast
          ring
      _ = ∑ z ∈ U, (∑ i, L i * p i z) / 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => (Finset.sum_div _ _ _).symm
      _ ≤ ∑ _z ∈ U, (1 : ℝ) / 2 := Finset.sum_le_sum fun z _ => by linarith [hcap z]
      _ = U.card / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have h5 : (Q.toLeft.card : ℝ) * 2 ≤ U.card := by exact_mod_cast h1
  have h6 : (Q.toLeft.card : ℝ) + Q.toRight.card = Q.card := by
    exact_mod_cast Finset.card_toLeft_add_card_toRight
  have : (Q.card : ℝ) ≤ U.card := by linarith
  exact_mod_cast this

/-- The core of Theorem 1.2: branch vertices `x` and subdivision vertices `w`, all distinct. -/
theorem ramsey_core {n m N : ℕ} (T : Fin N → Fin N → Prop) (hT : ramseyIsTournament T)
    (src dst : Fin m → Fin n) (harc : ∀ arc, src arc < dst arc) (hN : 26 * n + 546 * m ≤ N) :
    ∃ (x : Fin n → Fin N) (w : Fin m → Fin N), Function.Injective (Sum.elim x w) ∧
      ∀ a, T (x (src a)) (w a) ∧ T (w a) (x (dst a)) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : Fin n → ℕ, ∀ i, r i = (Finset.univ.filter fun a => src a = i).card :=
    ⟨_, fun _ => rfl⟩
  have hrsum : ∑ i, r i = m := by
    have h := Finset.card_eq_sum_card_fiberwise (f := src) (s := Finset.univ) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => hr i
  obtain ⟨p, S, h1, h2, h3, h4, h5⟩ := ramsey_three_three N n T hT (fun i => 42 * r i + 2)
    (fun i => Nat.succ_pos _) (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      omega)
  have hp0 : ∀ i z, 0 ≤ p i z := fun i z => ((h1 i).1.1 z).1
  have hL0 : ∀ i, (0 : ℝ) < 12 * ((42 * r i + 2 : ℕ) : ℝ) := fun i => by
    have : (0 : ℝ) < ((42 * r i + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    linarith
  have hcap : ∀ i z, p i z ≤ 1 / (12 * ((42 * r i + 2 : ℕ) : ℝ)) := by
    intro i z
    rw [le_div_iff₀ (hL0 i), mul_comm]
    exact (Finset.single_le_sum (f := fun i => 12 * ((42 * r i + 2 : ℕ) : ℝ) * p i z)
      (fun i _ => mul_nonneg (hL0 i).le (hp0 i z)) (Finset.mem_univ i)).trans (h3 z)
  -- choose the candidate pairs from the last index down to the first
  have hC : ∀ k ≤ n, ∃ C : Fin n → Finset (Fin N), ∀ i : Fin n, n - k ≤ i.1 →
      (C i).card = 2 ∧ C i ⊆ S i ∧ ∀ x ∈ C i, ramseyCandidateGood T (p i)
        (12 * ((42 * r i + 2 : ℕ) : ℝ)) (ramseyCandidateSlots src dst C i) x := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => ∅, fun i hi => absurd i.2 (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨C, hC⟩ := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i : Fin n, i.1 = n - (k + 1) := ⟨⟨n - (k + 1), by omega⟩, rfl⟩
      have hlt : ∀ j, i < j → n - k ≤ j.1 := fun j hj => by
        have : i.1 < j.1 := hj
        omega
      have hbad := ramsey_four_one n m N T hT src dst harc i (S i) C (p i)
        (fun j hj => ⟨(hC j (hlt j hj)).1,
          (h2 i j hj.ne).mono_right (hC j (hlt j hj)).2.1⟩) (h1 i).1
        (by rw [← hr]; exact (h1 i).2.1) (by rw [← hr]; exact hcap i) (by rw [← hr]; exact h5 i)
        (fun j hj x hx y hy => h4 i j hj x hx y ((hC j (hlt j hj)).2.1 hy))
      rw [← hr] at hbad
      have hgood : 2 ≤ (S i \ ramseyBadCandidates T (p i) (12 * ((42 * r i + 2 : ℕ) : ℝ))
          (ramseyCandidateSlots src dst C i) (S i)).card := by
        have := Finset.le_card_sdiff (ramseyBadCandidates T (p i) (12 * ((42 * r i + 2 : ℕ) : ℝ))
          (ramseyCandidateSlots src dst C i) (S i)) (S i)
        rw [(h1 i).2.1] at this
        omega
      obtain ⟨D, hDS, hD⟩ := Finset.exists_subset_card_eq hgood
      have hslots : ∀ j : Fin n, i ≤ j → ramseyCandidateSlots src dst (Function.update C i D) j =
          ramseyCandidateSlots src dst C j := by
        intro j hj
        ext a
        simp only [ramseyCandidateSlots, Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun ha => ?_
        have : dst a.1 ≠ i := (hj.trans_lt (ha ▸ harc a.1)).ne'
        rw [Function.update_of_ne this]
      refine ⟨Function.update C i D, fun j hj => ?_⟩
      have hij : i ≤ j := by
        rw [Fin.le_def]
        omega
      rw [hslots j hij]
      rcases hij.eq_or_lt with h | h
      · subst h
        rw [Function.update_self]
        refine ⟨hD, fun x hx => (Finset.mem_sdiff.1 (hDS hx)).1, fun x hx => ?_⟩
        have h := Finset.mem_sdiff.1 (hDS hx)
        by_contra hcon
        refine h.2 ?_
        rw [ramseyBadCandidates, Finset.mem_filter]
        exact ⟨h.1, hcon⟩
      · rw [Function.update_of_ne h.ne']
        exact hC j (hlt j h)
  obtain ⟨C, hC⟩ := hC n le_rfl
  have hC : ∀ i, (C i).card = 2 ∧ C i ⊆ S i ∧ ∀ x ∈ C i, ramseyCandidateGood T (p i)
      (12 * ((42 * r i + 2 : ℕ) : ℝ)) (ramseyCandidateSlots src dst C i) x :=
    fun i => hC i (by omega)
  have hall := ramsey_four_two n m N T hT src dst harc C p (fun i => ⟨(hC i).1, (h1 i).1⟩)
    (fun i j hij => (h2 i j hij).mono (hC i).2.1 (hC j).2.1)
    (by simpa only [← hr] using h3) (by simpa only [← hr] using fun i => (hC i).2.2)
  obtain ⟨f, hf, hfr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun (w : {w // w ∈ ramseyHallFixtures src dst C}) (z : Fin N) =>
      ramseyHallNeighbor T C w.1 z)).1 (by
    intro A
    have h := hall (A.map (Function.Embedding.subtype _)) fun w hw => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hw
      exact a.2
    rw [Finset.card_map] at h
    refine h.trans (Finset.card_le_card fun z hz => ?_)
    rw [ramseyHallNeighborhood, Finset.mem_filter] at hz
    obtain ⟨_, w, hw, hz⟩ := hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hw
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ha, hz⟩)
  have hl : ∀ i, Sum.inl i ∈ ramseyHallFixtures src dst C := fun i => by
    rw [ramseyHallFixtures, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, trivial⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin n → Fin N, ∀ i, x i = f ⟨Sum.inl i, hl i⟩ := ⟨_, fun _ => rfl⟩
  have hxC : ∀ i, x i ∈ C i := fun i => by
    rw [hx]
    exact hfr ⟨Sum.inl i, hl i⟩
  have hm : ∀ a, Sum.inr (a, x (src a), x (dst a)) ∈ ramseyHallFixtures src dst C := fun a => by
    rw [ramseyHallFixtures, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hxC _, hxC _⟩
  refine ⟨x, fun a => f ⟨_, hm a⟩, ?_, fun a => hfr ⟨_, hm a⟩⟩
  rintro (i | a) (j | b) h
  · simp only [Sum.elim_inl, hx] at h
    exact congrArg Sum.inl (Sum.inl.inj (congrArg Subtype.val (hf h)))
  · simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [hx i] at h
    exact absurd (congrArg Subtype.val (hf h)) (by simp)
  · simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [hx j] at h
    exact absurd (congrArg Subtype.val (hf h)) (by simp)
  · simp only [Sum.elim_inr] at h
    have := congrArg Subtype.val (hf h)
    simp only [Sum.inr.injEq, Prod.mk.injEq] at this
    rw [this.1]

theorem ramsey_insert {N : ℕ} {T : Fin N → Fin N → Prop} (hT : ramseyIsTournament T)
    (a : Fin N) : ∀ l : List (Fin N), a ∉ l → l.IsChain T →
      ∃ l' : List (Fin N), l'.Perm (a :: l) ∧ l'.IsChain T ∧
        ∀ b, (∀ c ∈ (a :: l).head? , T b c) → (∀ c ∈ l.head?, T b c) → ∀ c ∈ l'.head?, T b c := by
  intro l
  induction l with
  | nil => exact fun _ _ => ⟨[a], List.Perm.refl _, by simp, fun b h _ => h⟩
  | cons c l ih =>
    intro ha hl
    by_cases hac : T a c
    · exact ⟨a :: c :: l, List.Perm.refl _, List.IsChain.cons_cons hac hl, fun b h _ => h⟩
    · have hne : a ≠ c := fun h => ha (h ▸ List.mem_cons_self)
      have hca : T c a := by
        by_contra h
        exact hac ((hT.2 a c hne).2 h)
      obtain ⟨l', hp, hc, hh⟩ := ih (fun h => ha (List.mem_cons_of_mem _ h)) hl.tail
      refine ⟨c :: l', (hp.cons c).trans (List.Perm.swap a c l), ?_, fun b _ h => by simpa using h⟩
      refine List.isChain_cons.2 ⟨hh c (by simpa using hca) (List.isChain_cons.1 hl).1, hc⟩

/-- Rédei: the vertices of a duplicate-free list can be ordered into a directed path. -/
theorem ramsey_redei {N : ℕ} {T : Fin N → Fin N → Prop} (hT : ramseyIsTournament T) :
    ∀ l : List (Fin N), l.Nodup → ∃ l' : List (Fin N), l'.Perm l ∧ l'.IsChain T := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨[], List.Perm.refl _, by simp⟩
  | cons a l ih =>
    intro h
    obtain ⟨l₁, hp, hc⟩ := ih (List.nodup_cons.1 h).2
    obtain ⟨l₂, hp', hc', _⟩ := ramsey_insert hT a l₁
      (fun h' => (List.nodup_cons.1 h).1 (hp.mem_iff.1 h')) hc
    exact ⟨l₂, hp'.trans (hp.cons a), hc'⟩

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n m k src dst hk harc cutoff T hT
  obtain ⟨e⟩ : Nonempty ((Σ a : Fin m, Fin (k a)) ≃ Fin (∑ a, k a)) :=
    ⟨Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])⟩
  obtain ⟨x, w, hinj, hxw⟩ := ramsey_core T hT (fun s => src (e.symm s).1)
    (fun s => dst (e.symm s).1) (fun s => harc _)
    (by change _ ≤ 546 * (n + ∑ a, k a); omega)
  have hwinj : Function.Injective w := fun s t h => by
    have := hinj (a₁ := Sum.inr s) (a₂ := Sum.inr t) h
    simpa using this
  have hxinj : Function.Injective x := fun s t h => by
    have := hinj (a₁ := Sum.inl s) (a₂ := Sum.inl t) h
    simpa using this
  have hxwne : ∀ i s, x i ≠ w s := fun i s h => by
    have := hinj (a₁ := Sum.inl i) (a₂ := Sum.inr s) h
    simp at this
  have hl : ∀ a, ∃ l : List (Fin cutoff), l.Perm (List.ofFn fun j => w (e ⟨a, j⟩)) ∧
      l.IsChain T := fun a => by
    refine ramsey_redei hT _ (List.nodup_ofFn.2 fun i j h => ?_)
    have := e.injective (hwinj h)
    simpa using this
  choose l hlp hlc using hl
  have hlen : ∀ a, (l a).length = k a := fun a => by
    rw [(hlp a).length_eq, List.length_ofFn]
  have hlm : ∀ a, ∀ v ∈ l a, ∃ j, w (e ⟨a, j⟩) = v := fun a v hv => by
    have := (hlp a).mem_iff.1 hv
    rwa [List.mem_ofFn'] at this
  have hlnd : ∀ a, (l a).Nodup := fun a => by
    rw [(hlp a).nodup_iff]
    refine List.nodup_ofFn.2 fun i j h => ?_
    have := e.injective (hwinj h)
    simpa using this
  obtain ⟨g, hg⟩ : ∃ g : (Σ a : Fin m, Fin (k a)) → Fin cutoff, ∀ a j,
      g ⟨a, j⟩ = (l a)[j.1]'(by rw [hlen]; exact j.2) := ⟨fun s => (l s.1)[s.2.1]'(by rw [hlen]; exact s.2.2), fun _ _ => rfl⟩
  have hgm : ∀ a j, ∃ j', w (e ⟨a, j'⟩) = g ⟨a, j⟩ := fun a j => by
    rw [hg]
    exact hlm a _ (List.getElem_mem _)
  have hginj : Function.Injective g := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    obtain ⟨i', hi⟩ := hgm a i
    obtain ⟨j', hj⟩ := hgm b j
    have h1 := e.injective (hwinj (hi.trans (h.trans hj.symm)))
    have hab : a = b := congrArg Sigma.fst h1
    subst hab
    rw [hg, hg] at h
    have := (hlnd a).getElem_inj_iff.1 h
    rw [Fin.ext this]
  have hgx : ∀ a j, T (x (src a)) (g ⟨a, j⟩) ∧ T (g ⟨a, j⟩) (x (dst a)) := fun a j => by
    obtain ⟨j', hj⟩ := hgm a j
    have := hxw (e ⟨a, j'⟩)
    rw [hj] at this
    simpa using this
  refine ⟨⟨Sum.elim x g, ?_⟩, fun a j hj => ?_⟩
  · rintro (i | ⟨a, s⟩) (j | ⟨b, t⟩) h
    · exact congrArg Sum.inl (hxinj h)
    · obtain ⟨t', ht⟩ := hgm b t
      exact absurd (h.trans ht.symm) (hxwne _ _)
    · obtain ⟨t', ht⟩ := hgm a s
      exact absurd (h.symm.trans ht.symm) (hxwne _ _)
    · exact congrArg Sum.inr (hginj h)
  · have hka := hk a
    change T (Sum.elim x g _) (Sum.elim x g _)
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have : (0 : ℕ) + 1 - 1 < k a := by omega
      simp only [ramseySubdivisionWalkVertex, ite_true, this, dite_true]
      exact (hgx a _).1
    · have h0 : j ≠ 0 := hj0.ne'
      have h1 : j - 1 < k a := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h2 | h2
      · have h3 : j + 1 - 1 < k a := by omega
        simp only [ramseySubdivisionWalkVertex, h0, ite_false, h1, dite_true, h3,
          Nat.succ_ne_zero, Sum.elim_inr]
        rw [hg, hg]
        have h4 := List.isChain_iff_getElem.1 (hlc a) (j - 1) (by rw [hlen]; omega)
        convert h4 using 2
        all_goals simp
        all_goals omega
      · have h3 : ¬ j + 1 - 1 < k a := by omega
        simp only [ramseySubdivisionWalkVertex, h0, ite_false, h1, dite_true, h3, dite_false,
          Nat.succ_ne_zero, Sum.elim_inr]
        exact (hgx a _).2
