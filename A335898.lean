-- Prepared by @formal-proof-notes using OpenAI Codex. Apache-2.0.
-- PROJECT FRONTIER. OEIS A335898. Partial results only. Lean 4.33.1.
-- Based on the statement by @eltociear and PRs 163548, 262882.
-- Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. See LICENSE and NOTICE.

-- OriginalStatement.lean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD
import Mathlib.Order.Filter.AtTopBot.Basic

-- Definitions from statements/oeis-a335898.lean by @eltociear.
-- Left to Solve, Apache-2.0. See README.md.
namespace OMA.S_oeis_a335898

/-- `pref k` is the list `[a 0, a 1, …, a (k + 2)]`, with the placeholder `a 0 = 0`. -/
def pref : ℕ → List ℕ
  | 0 => [0, 1, 1]
  | k + 1 =>
    let l := pref k
    let n := l.length
    l ++ [l.getD ((n - 1) / l.getD (n - 1) 0) 0 + l.getD ((n - 2) / l.getD (n - 2) 0) 0]

/-- OEIS A335898. -/
def a (n : ℕ) : ℕ := (pref n).getD n 0

/-- The unmodified type of the upstream main, stored as a proposition. -/
def Goal : Prop := ∀ v : ℕ, 1 ≤ v → ∃ n : ℕ, 1 ≤ n ∧ a n = v

end OMA.S_oeis_a335898

-- Lemmas.lean
namespace Frontier
open OMA.S_oeis_a335898

theorem length_pref (k : ℕ) : (pref k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pref, ih]

theorem stable {k l i : ℕ} (h : k ≤ l) (hi : i < k+3) :
    (pref l).getD i 0 = (pref k).getD i 0 := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ l h ih =>
    rw [pref, List.getD_append _ _ _ _ (by rw [length_pref]; omega)]
    exact ih

theorem access {k i : ℕ} (hi : i < k+3) : (pref k).getD i 0 = a i := by
  unfold a
  rcases Nat.le_total i k with h | h
  · exact stable h (by omega)
  · exact (stable h hi).symm

def q (i : ℕ) := i / a i

theorem q_le (i : ℕ) : q i ≤ i := Nat.div_le_self _ _

theorem recurrence (k : ℕ) : a (k+3) = a (q (k+2)) + a (q (k+1)) := by
  rw [← access (k := k+1) (by omega : k+3 < k+1+3)]
  rw [pref, List.getD_append_right _ _ _ _ (by rw [length_pref])]
  simp only [length_pref, Nat.sub_self, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    Option.getD_some]
  simp only [← List.getD_eq_getElem?_getD, show k+3-1 = k+2 by omega,
    show k+3-2 = k+1 by omega]
  rw [access (k := k) (i := k+2) (by omega), access (k := k) (i := k+1) (by omega)]
  exact congrArg₂ (· + ·) (access ((q_le (k+2)).trans_lt (by omega)))
    (access ((q_le (k+1)).trans_lt (by omega)))

def b (i : ℕ) := a (q i)

theorem rec_two {n : ℕ} (hn : 3 ≤ n) : a n = b (n-2) + b (n-1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  rw [recurrence, Nat.add_comm (a _)]
  rfl

/-- A band ending at r, annotated with the last two low values.
The interval extension argument is adapted from @connoranderson’s and @jh005479-sudo’s
Booker-Alkan reductions, in particular PR 262882 (see references.md). -/
structure Band (v t r : ℕ) : Prop where
  big : 8 ≤ v
  gap : 6*v+2 ≤ t
  wide : 2*(t+1)+4 ≤ r
  room : r+2 ≤ 2*v*(t-2)
  cap : ∀ i, i ≤ r → a i ≤ v
  history : ∃ p, 2*v*p+1 ≤ r ∧ ∀ i, p ≤ i → i ≤ r → v ≤ 2*a i
  flat : ∀ i, t < i → i ≤ r → a i = v
  prev : a (t-2) = v
  penult : a (t-1)+1 = v
  last : a t+1 = v
  jump : a (r+1) = v+1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem init_table :
    ∀ i : Fin 234, let x := (pref 231).getD i.val 0
                   (i.val ≤ 232 → x ≤ 8) ∧ (14 ≤ i.val → x ≥ 4) ∧
                   (111 < i.val → i.val ≤ 232 → x = 8) ∧
                   (i.val = 109 → x = 8) ∧ (i.val = 110 → x = 7) ∧
                   (i.val = 111 → x = 7) ∧ (i.val = 233 → x = 9) := by
  decide +kernel

theorem init_band : Band 8 111 232 := by
  have tab (i : ℕ) (hi : i < 234) :
      (i ≤ 232 → a i ≤ 8) ∧ (14 ≤ i → a i ≥ 4) ∧
      (111 < i → i ≤ 232 → a i = 8) ∧
      (i = 109 → a i = 8) ∧ (i = 110 → a i = 7) ∧ (i = 111 → a i = 7) ∧
      (i = 233 → a i = 9) := by
    rw [← access (k := 231) hi]
    exact init_table ⟨i,hi⟩
  refine ⟨by decide, by decide, by decide, by decide, ?_, ⟨14,by decide,?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => (tab i (by omega)).1 hi
  · intro i li ui
    have := (tab i (by omega)).2.1 li
    omega
  · exact fun i li ui => (tab i (by omega)).2.2.1 li ui
  · exact (tab 109 (by decide)).2.2.2.1 rfl
  · exact congrArg (· + 1) ((tab 110 (by decide)).2.2.2.2.1 rfl)
  · exact congrArg (· + 1) ((tab 111 (by decide)).2.2.2.2.2.1 rfl)
  · exact (tab 233 (by decide)).2.2.2.2.2.2 rfl

variable {v t r : ℕ}

theorem extend (H : Band v t r) (n : ℕ) (hn : t < n) (hr : n ≤ 2*v*(r+1)) :
    v ≤ a n ∧ a n ≤ 2*v ∧ (2*v*(t+1)+2 ≤ n → a n = 2*v) := by
  have hv := H.big
  have ht := H.gap
  have hw := H.wide
  have hu := H.room
  have sh := Nat.mul_le_mul_left (2*v) (show t-2 ≤ t+1 by omega)
  obtain ⟨p, hp, hist⟩ := H.history
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n ≤ r
    · rw [H.flat n hn e]
      omega
    have one (j : ℕ) (lo : n ≤ j+2) (hi : j < n) :
        v ≤ 2*b j ∧ b j ≤ v ∧ (2*v*(t+1)+2 ≤ n → b j = v) := by
      obtain ⟨jl,ju,jf⟩ := ih j hi (by omega) (by omega)
      have pos : 0 < a j := by omega
      have left : p ≤ q j := by
        apply (Nat.le_div_iff_mul_le pos).mpr
        rw [Nat.mul_comm]
        exact (Nat.mul_le_mul_right p ju).trans (by omega)
      have right : q j ≤ r := by
        suffices q j < r+1 by omega
        apply (Nat.div_lt_iff_lt_mul pos).mpr
        by_cases c : 2*v*(t+1)+2 ≤ j
        · rw [jf c, Nat.mul_comm]
          omega
        · have hh := Nat.mul_le_mul (show 2*(t+1)+2 ≤ r+1 by omega) jl
          rw [show (2*(t+1)+2)*v = 2*v*(t+1)+2*v by ring] at hh
          omega
      refine ⟨hist _ left right, H.cap _ right, fun hc => H.flat _ ?_ right⟩
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right (t+1) ju).trans (by omega)
    obtain ⟨p₁,p₂,p₃⟩ := one (n-2) (by omega) (by omega)
    obtain ⟨q₁,q₂,q₃⟩ := one (n-1) (by omega) (by omega)
    rw [rec_two (by omega)]
    exact ⟨by omega, by omega, fun h => by rw [p₃ h,q₃ h]; omega⟩

end Frontier

-- Wave.lean
namespace Frontier
open OMA.S_oeis_a335898
variable {v t r : ℕ}

def start (v t : ℕ) := 2*v*(t-1)
def stop (v t : ℕ) := 2*v*(t+1)
def lastLow (v t : ℕ) := start v t + 3*((4*v-1)/3) + 2

theorem geometry (H : Band v t r) :
    r+2 ≤ 2*v*(t-2) ∧ 2*v*(t-2)+2*v = start v t ∧
    stop v t = start v t + 4*v ∧ stop v t + 2 ≤ (r+1)*v ∧
    stop v t + 2 ≤ 2*v*(r+1) ∧ (t+1)*(2*v-1)+2 ≤ start v t := by
  have hv := H.big
  have ht := H.gap
  have hr := H.wide
  have hh := Nat.mul_le_mul_right v hr
  have h1 := Nat.mul_le_mul_left (2*v) (show t+2 ≤ r+1 by omega)
  unfold start stop
  refine ⟨H.room, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.mul_succ, show (t-2).succ = t-1 by omega]
  · rw [show t+1 = t-1+2 by omega]; ring
  · nlinarith
  · nlinarith
  · have h2 : (t+1)*(2*v-1) + (t+1) = (t+1)*(2*v) := by
      rw [← Nat.mul_succ, show (2*v-1).succ = 2*v by omega]
    have h3 : 2*v*(t-1)+2*v = 2*v*t := by
      rw [← Nat.mul_succ, show (t-1).succ = t by omega]
    nlinarith

/-- Only a full denominator can sample either of the two final low terms. -/
theorem sample (H : Band v t r) (j : ℕ)
    (lo : start v t ≤ j+2) (hi : j ≤ stop v t + 1) :
    b j = if start v t ≤ j ∧ j < stop v t ∧ a j = 2*v then v-1 else v := by
  have hv := H.big
  have ht := H.gap
  have hr := H.wide
  obtain ⟨room,pre,len,wide,high,guard⟩ := geometry H
  obtain ⟨al,au,_⟩ := extend H j (by omega) (by omega)
  have ap : 0 < a j := by omega
  have up : q j ≤ r := by
    suffices q j < r+1 by omega
    apply (Nat.div_lt_iff_lt_mul ap).mpr
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left (r+1) al)
  have bound : t-2 ≤ q j := by
    apply (Nat.le_div_iff_mul_le ap).mpr
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right (t-2) au).trans (by omega)
  by_cases eq : a j = 2*v
  · have div1 : t-1 ≤ q j ↔ start v t ≤ j := by
      unfold q start
      rw [Nat.le_div_iff_mul_le ap, eq, Nat.mul_comm]
    have div2 : t+1 ≤ q j ↔ stop v t ≤ j := by
      unfold q stop
      rw [Nat.le_div_iff_mul_le ap, eq, Nat.mul_comm]
    by_cases l : j < start v t
    · rw [if_neg (by omega), b, show q j = t-2 by omega, H.prev]
    by_cases u : j < stop v t
    · rw [if_pos (by omega), b]
      rcases (show q j = t-1 ∨ q j = t by omega) with e | e
      · rw [e]; have := H.penult; omega
      · rw [e]; have := H.last; omega
    · rw [if_neg (by omega), b, H.flat _ (by omega) up]
  · have l : t+1 ≤ q j := by
      apply (Nat.le_div_iff_mul_le ap).mpr
      exact (Nat.mul_le_mul_left (t+1) (show a j ≤ 2*v-1 by omega)).trans (by omega)
    rw [if_neg (by omega), b, H.flat _ l up]

theorem wave (H : Band v t r) (n : ℕ) (lo : start v t ≤ n) (hi : n ≤ stop v t) :
    a n = if (n-start v t)%3 = 0 then 2*v else 2*v-1 := by
  have hv := H.big
  obtain ⟨room,pre,len,_,_,_⟩ := geometry H
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have step (j : ℕ) (lj : n ≤ j+2) (hj : j < n) :
        b j = if start v t ≤ j ∧ (j-start v t)%3 = 0 then v-1 else v := by
      rw [sample H j (by omega) (by omega)]
      by_cases c : start v t ≤ j
      · rw [ih j hj c (by omega)]
        split_ifs <;> omega
      · rw [if_neg (by omega), if_neg (by omega)]
    rw [rec_two (by omega), step (n-2) (by omega) (by omega),
      step (n-1) (by omega) (by omega)]
    split_ifs <;> omega

theorem edge (H : Band v t r) :
    a (lastLow v t-2) = 2*v ∧ a (lastLow v t-1)+1 = 2*v ∧
    a (lastLow v t)+1 = 2*v ∧
    ∀ n, lastLow v t < n → n ≤ 2*v*(r+1) → a n = 2*v := by
  have hv := H.big
  have hr := H.wide
  obtain ⟨room,pre,len,_,_,_⟩ := geometry H
  have f (n : ℕ) (l : start v t ≤ n) (h : n ≤ start v t + 3*((4*v-1)/3) + 2) :
      a n = if (n-start v t)%3 = 0 then 2*v else 2*v-1 := by
    by_cases u : n ≤ stop v t
    · exact wave H n l u
    rw [rec_two (by omega), sample H (n-2) (by omega) (by omega),
      sample H (n-1) (by omega) (by omega), wave H (n-2) (by omega) (by omega)]
    split_ifs <;> omega
  unfold lastLow
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [f _ (by omega) (by omega), if_pos (by omega)]
  · rw [f _ (by omega) (by omega), if_neg (by omega)]; omega
  · rw [f _ (by omega) (by omega), if_neg (by omega)]; omega
  · intro n low high
    by_cases u : n ≤ stop v t
    · rw [wave H _ (by omega) u, if_pos (by omega)]
    by_cases w : n = stop v t + 1
    · rw [rec_two (by omega), sample H (n-2) (by omega) (by omega),
        sample H (n-1) (by omega) (by omega), wave H (n-2) (by omega) (by omega)]
      split_ifs <;> omega
    · exact (extend H n (by omega) high).2.2 (by unfold stop at *; omega)
end Frontier

-- Propagation.lean
namespace Frontier
open OMA.S_oeis_a335898
variable {v t r : ℕ}

theorem advance (H : Band v t r) :
    Band (2*v) (lastLow v t) (2*v*(r+1)) := by
  have hv := H.big
  have ht := H.gap
  have hw := H.wide
  obtain ⟨room,pre,len,_,_,_⟩ := geometry H
  obtain ⟨a₀,a₁,a₂,fl⟩ := edge H
  have hT : start v t + 2 ≤ lastLow v t ∧ lastLow v t ≤ stop v t + 1 := by
    unfold lastLow
    omega
  have hR := Nat.mul_le_mul_left (2*v) (show 2*(t+1)+5 ≤ r+1 by omega)
  rw [show 2*v*(2*(t+1)+5) = 2*stop v t + 10*v by unfold stop; ring] at hR
  refine ⟨by omega, by omega, by omega, ?_, ?_, ⟨t+1, ?_, ?_⟩, fl, a₀, a₁, a₂, ?_⟩
  · have aux := Nat.mul_le_mul_left (2*v) (show r+2 ≤ lastLow v t-2 by omega)
    rw [show 2*v*(r+2) = 2*v*(r+1)+2*v by ring] at aux
    rw [Nat.mul_assoc 2 (2*v) (lastLow v t-2)]
    omega
  · intro i hi
    by_cases c : i ≤ r
    · have := H.cap i c
      omega
    exact (extend H i (by omega) hi).2.1
  · rw [Nat.mul_assoc 2 (2*v) (t+1)]
    change 2 * stop v t + 1 ≤ _
    omega
  · intro i hi hj
    exact Nat.mul_le_mul_left 2 (extend H i hi hj).1
  · let u := 2*v*(r+1)
    have ul : lastLow v t + 2 ≤ u := by unfold u; omega
    have eu : a u = 2*v := fl _ (by omega) le_rfl
    have ep : a (u-1) = 2*v := fl _ (by omega) (by omega)
    have qp : q (u-1) = r := by
      unfold q
      rw [ep]
      have h : u = r*(2*v)+2*v := by unfold u; ring
      apply le_antisymm
      · suffices (u-1)/(2*v) < r+1 by omega
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.add_mul, Nat.one_mul]
        omega
      · rw [Nat.le_div_iff_mul_le (by omega)]
        omega
    have qu : q u = r+1 := by
      unfold q
      rw [eu]
      exact Nat.mul_div_cancel_left _ (by omega)
    change a (u+1) = _
    rw [rec_two (by omega), show u+1-2 = u-1 by omega, show u+1-1 = u by omega,
      b, b, qp, qu, H.flat _ (by omega) le_rfl, H.jump]
    omega

def level (k : ℕ) := 2^(k+3)
def left : ℕ → ℕ
  | 0 => 111
  | k+1 => lastLow (level k) (left k)
def right : ℕ → ℕ
  | 0 => 232
  | k+1 => 2*level k*(right k+1)

theorem next_level (k : ℕ) : level (k+1) = 2*level k := by
  unfold level
  rw [show k+1+3 = k+3+1 by omega, pow_succ, Nat.mul_comm]

theorem all_bands (k : ℕ) : Band (level k) (left k) (right k) := by
  induction k with
  | zero => exact init_band
  | succ k ih =>
    rw [left, right, next_level]
    exact advance ih

theorem left_increases (k : ℕ) : left k < left (k+1) := by
  have H := all_bands k
  have hw := H.wide
  obtain ⟨h1,h2,_,_,_,_⟩ := geometry H
  rw [left, lastLow]
  omega

theorem left_mono {k j : ℕ} (h : k ≤ j) : left k ≤ left j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (left_increases j).le

theorem tail_local (k j : ℕ) (hk : k ≤ j) (n : ℕ) (h : left k < n) (hi : n ≤ right j) :
    level k ≤ a n := by
  induction j, hk using Nat.le_induction with
  | base => exact ((all_bands k).flat n h hi).ge
  | succ j hj ih =>
    by_cases hn : n ≤ right j
    · exact ih hn
    have hw := (all_bands j).wide
    rw [right] at hi
    have le : level k ≤ level j := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hj 3)
    exact le.trans (extend (all_bands j) n (by omega) hi).1

theorem tail_bound (k n : ℕ) (h : left k < n) : level k ≤ a n := by
  have aux (j : ℕ) : j ≤ left j := by
    induction j with
    | zero => omega
    | succ j ih => have := left_increases j; omega
  have := aux (k+n)
  have hw := (all_bands (k+n)).wide
  exact tail_local k (k+n) (by omega) n h (by omega)

end Frontier

-- Proof.lean
namespace Frontier
open OMA.S_oeis_a335898

/-- Exact last index below each dyadic level, and the two samples before it. -/
theorem last_exit (k : ℕ) :
    a (left k-2) = level k ∧ a (left k-1)+1 = level k ∧ a (left k)+1 = level k ∧
    (∀ n, left k < n → level k ≤ a n) ∧ a (left k+1) = level k := by
  have H := all_bands k
  have := H.wide
  exact ⟨H.prev,H.penult,H.last,tail_bound k,H.flat _ (by omega) (by omega)⟩

theorem exact_right (k : ℕ) :
    (∀ n, n ≤ right k → a n ≤ level k) ∧
    (∀ n, left k < n → n ≤ right k → a n = level k) ∧ a (right k+1) = level k+1 :=
  ⟨(all_bands k).cap,(all_bands k).flat,(all_bands k).jump⟩

/-- An unconditional slice of the range question, including the small levels. -/
theorem mersenne_hits (s : ℕ) (hs : 1 ≤ s) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = 2^s-1 := by
  by_cases h : s ≤ 2
  · rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨7,by decide,by decide⟩
  obtain ⟨k,rfl⟩ : ∃ k, s=k+3 := ⟨s-3,by omega⟩
  have H := all_bands k
  have := H.gap
  have e := H.last
  refine ⟨left k, by omega, ?_⟩
  change a (left k) = level k - 1
  omega

/-- Exact local law at the left end of the next long constant block. -/
theorem terminal_pattern (k d : ℕ) (hd : d ≤ 4*level k) :
    a (start (level k) (left k)+d) =
      if d%3 = 0 then level (k+1) else level (k+1)-1 := by
  have H := all_bands k
  have h := (geometry H).2.2.1
  rw [wave H _ (by omega) (by omega), Nat.add_sub_cancel_left, next_level]

/-- A complete decomposition of the original goal into finite interior windows. -/
def Interior : Prop := ∀ k m : ℕ, level k+2 ≤ m → m+2 ≤ level (k+1) →
  ∃ n : ℕ, right k < n ∧ n < start (level k) (left k) ∧ a n = m

theorem interior_location (k m n : ℕ) (low : level k+2 ≤ m) (high : m+2 ≤ level (k+1))
    (e : a n = m) : right k < n ∧ n < start (level k) (left k) := by
  constructor
  · by_contra! h
    have := (all_bands k).cap _ h
    omega
  · by_contra! h
    have H := all_bands k
    have hv := H.big
    have len := (geometry H).2.2.1
    have lv := next_level k
    by_cases h' : n ≤ stop (level k) (left k)
    · have := wave H n h h'
      split at this <;> omega
    by_cases later : left (k+1) < n
    · have := tail_bound _ _ later
      omega
    have : left (k+1) ≤ stop (level k) (left k) + 1 := by rw [left,lastLow]; omega
    have x := (all_bands (k+1)).last
    rw [show n = left (k+1) by omega] at e
    omega

theorem small_hits (m : ℕ) (pos : 1 ≤ m) (h : m ≤ 7) : ∃ n, 1 ≤ n ∧ a n = m := by
  rcases (show m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨7, by decide, by decide⟩
  · exact ⟨11, by decide, by decide +kernel⟩
  · exact ⟨29, by decide, by decide +kernel⟩
  · exact ⟨36, by decide, by decide +kernel⟩
  · exact ⟨67, by decide, by decide +kernel⟩

theorem dyadic_cover (m : ℕ) (hm : 8 ≤ m) : ∃ k, level k ≤ m ∧ m < level (k+1) := by
  suffices ∀ j, m < level j → ∃ k, level k ≤ m ∧ m < level (k+1) by
    apply this m
    exact lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := m+3))
  intro j
  induction j with
  | zero => change m < 8 → _; omega
  | succ j ih =>
    intro h
    rcases Nat.lt_or_ge m (level j) with l|l
    · exact ih l
    · exact ⟨j,l,h⟩

theorem goal_iff_interior : Goal ↔ Interior := by
  constructor
  · intro g k m l u
    obtain ⟨n,_,e⟩ := g m (by omega)
    obtain ⟨x,y⟩ := interior_location k m n l u e
    exact ⟨n,x,y,e⟩
  · intro g m pos
    by_cases sm : m ≤ 7
    · exact small_hits m pos sm
    obtain ⟨k,l,h⟩ := dyadic_cover m (by omega)
    have H := all_bands k
    have hw := H.wide
    by_cases c : m = level k
    · exact ⟨right k, by omega, (H.flat _ (by omega) le_rfl).trans c.symm⟩
    by_cases d : m = level k+1
    · exact ⟨right k+1,by omega,H.jump.trans d.symm⟩
    by_cases e : m+1 = level (k+1)
    · have T := all_bands (k+1)
      have := T.gap
      have := T.last
      exact ⟨left (k+1),by omega,by omega⟩
    obtain ⟨n,x,_,f⟩ := g k m (by omega) (by omega)
    exact ⟨n,by omega,f⟩

end Frontier

-- Index.lean
namespace Frontier
open OMA.S_oeis_a335898

/-- Bound the two children and justify that the fallback is never used.
This is also implicit in BookerAlkan.basic, PR 163548. -/
theorem valid (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ a n ∧ a n ≤ n ∧ (3 ≤ n → 2 ≤ a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n ≤ 4
    · rcases (show n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with rfl|rfl|rfl|rfl <;> decide
    have child (i : ℕ) (li : 3 ≤ i) (ui : i < n) :
        1 ≤ b i ∧ 2*b i ≤ i := by
      obtain ⟨p,u,e⟩ := ih i ui (by omega)
      have l : 0 < q i := Nat.div_pos u p
      have sub := q_le i
      have w : q i ≤ i/2 := Nat.div_le_div_left (e li) (by decide)
      have h := ih (q i) (by omega) l
      unfold b
      omega
    have := child (n-1) (by omega) (by omega)
    have := child (n-2) (by omega) (by omega)
    rw [rec_two (by omega)]
    omega

theorem valid_index (n : ℕ) (h : 1 ≤ n) : 1 ≤ q n ∧ q n ≤ n :=
  ⟨Nat.div_pos (valid n h).2.1 (valid n h).1,q_le n⟩

/-- Four equal consecutive entries force an even height. -/
theorem four_equal (j d : ℕ) (hj : 1 ≤ j) (hd : 2 ≤ d)
    (h0 : a j = d) (h1 : a (j+1) = d) (h2 : a (j+2) = d) (h3 : a (j+3) = d) :
    d = 2 * a ((j+1)/d) := by
  have s : a (j/d) + a ((j+1)/d) = d := by
    have e := rec_two (n := j+2) (by omega)
    rw [show j+2-2=j by omega, show j+2-1=j+1 by omega,b,b,q,q,h0,h1,h2] at e
    exact e.symm
  have t : a ((j+1)/d) + a ((j+2)/d) = d := by
    have e := recurrence j
    rw [q,q,h2,h1,h3] at e
    omega
  have span : (j+2)/d ≤ j/d+1 := by
    suffices (j+2)/d < j/d+2 by omega
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.add_mul, Nat.mul_comm (j/d)]
    have := Nat.mod_add_div j d
    have := Nat.mod_lt j (by omega : 0 < d)
    omega
  have l : j/d ≤ (j+1)/d := Nat.div_le_div_right (show j ≤ j+1 by omega)
  have u : (j+1)/d ≤ (j+2)/d := Nat.div_le_div_right (show j+1 ≤ j+2 by omega)
  rcases (show j/d = (j+1)/d ∨ (j+1)/d = (j+2)/d by omega) with h|h
  · rw [h] at s
    omega
  · rw [← h] at t
    omega

theorem odd_run_limit (j w : ℕ) (hj : 1 ≤ j) (hw : 1 ≤ w)
    (h0 : a j = 2*w+1) (h1 : a (j+1) = 2*w+1) (h2 : a (j+2) = 2*w+1) :
    a (j+3) ≠ 2*w+1 := by
  intro h3
  have := four_equal j (2*w+1) hj (by omega) h0 h1 h2 h3
  omega

theorem sharp_odd_run : a 97 = 7 ∧ a 98 = 7 ∧ a 99 = 7 := by
  decide +kernel
end Frontier

-- Longest.lean
namespace Frontier
open OMA.S_oeis_a335898

def Run (d s len : ℕ) : Prop := ∀ i, s ≤ i → i < s+len → a i = d

/-- A run of length d(m-1)+4 at d=2v forces a run of length m at v. -/
theorem project_run {v s len m : ℕ} (hv : 1 ≤ v) (hs : 1 ≤ s)
    (size : (2*v)*(m-1)+4 ≤ len) (run : Run (2*v) s len) :
    Run v ((s+1)/(2*v)) m := by
  intro p hp hp'
  let d := 2*v
  let i := max (s+1) (p*d)
  have hd : 0 < d := by unfold d; omega
  have h₁ : s+1 ≤ i := le_max_left _ _
  have h₂ : p*d ≤ i := le_max_right _ _
  have h₃ : i ≤ s+1+d*(m-1) := by
    apply max_le (by omega)
    have ep : p ≤ (s+1)/d + (m-1) := by unfold d; omega
    have z := Nat.mul_le_mul_right d ep
    rw [Nat.add_mul,Nat.mul_comm (m-1)] at z
    have := Nat.div_mul_le_self (s+1) d
    omega
  have ei : i/d = p := by
    apply le_antisymm
    · suffices i/d < p+1 by omega
      rw [Nat.div_lt_iff_lt_mul hd]
      apply max_lt
      · apply (Nat.div_lt_iff_lt_mul hd).mp
        exact Nat.lt_succ_of_le hp
      · rw [Nat.add_mul, Nat.one_mul]; omega
    · exact (Nat.le_div_iff_mul_le hd).mpr h₂
  change d*(m-1)+4 ≤ len at size
  have eq := four_equal (i-1) d (by omega) (by unfold d; omega)
    (run _ (by omega) (by omega)) (run _ (by omega) (by omega))
    (run _ (by omega) (by omega)) (run _ (by omega) (by omega))
  rw [show i-1+1 = i by omega, ei] at eq
  unfold d at eq
  omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
theorem rare_table : ∀ i : Fin 112, 42 ≤ i.val → (pref 109).getD i.val 0 = 4 → i.val = 58 := by
  decide +kernel

theorem rare_four (i : ℕ) (h : 42 ≤ i) (e : a i = 4) : i = 58 := by
  by_cases l : i < 112
  · apply rare_table ⟨i,l⟩ h
    exact (access (k := 109) (i := i) l).trans e
  have w := tail_bound 0 i (show 111 < i by omega)
  change 8 ≤ a i at w
  omega

theorem width_step (k : ℕ) :
    2*level k*(right k-left k-1)+4 ≤ right (k+1)-left (k+1) := by
  have H := all_bands k
  have hv := H.big
  have hw := H.wide
  have hs := (geometry H).2.2.1
  have h : left (k+1) ≤ 2*level k*(left k+1)+1 := by
    change left (k+1) ≤ stop (level k) (left k)+1
    rw [left,lastLow]; omega
  have c : 2*level k*(right k-left k-1) + 2*level k*(left k+1) + 2*level k =
      2*level k*(right k+1) := by
    rw [← Nat.mul_add, show right k-left k-1+(left k+1) = right k by omega, Nat.mul_add _ _ 1,
      Nat.mul_one]
  rw [right]
  omega

theorem no_later_copy (k s : ℕ) (hs : right k < s) :
    ¬ Run (level k) s (right k-left k) := by
  induction k generalizing s with
  | zero =>
    intro run
    change 232 < s at hs
    change Run 8 s 121 at run
    have pr := project_run (v := 4) (m := 15) (by decide) (by omega) (by decide) run
    change Run 4 ((s+1)/8) 15 at pr
    have c := rare_four ((s+1)/8+13) (by omega) (pr _ (by omega) (by omega))
    have e := rare_four ((s+1)/8+14) (by omega) (pr _ (by omega) (by omega))
    omega
  | succ k ih =>
    intro run
    have hv := (all_bands k).big
    rw [next_level] at run
    rw [right] at hs
    apply ih ((s+1)/(2*level k)) _ (project_run (by omega) (by omega) (width_step k) run)
    change right k+1 ≤ (s+1)/(2*level k)
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    omega

/-- The entire central block is the unique longest run at its height. -/
theorem unique_longest (k : ℕ) :
    Run (level k) (left k+1) (right k-left k) ∧
    ∀ s len : ℕ, 1 ≤ s → right k-left k ≤ len → Run (level k) s len →
      s = left k+1 ∧ len = right k-left k := by
  have H := all_bands k
  have hw := H.wide
  constructor
  · intro i l u
    exact H.flat i (by omega) (by omega)
  intro s len hs hl run
  by_cases early : s ≤ left k
  · have := run (left k) early (by omega)
    have := H.last
    omega
  by_cases late : right k < s
  · exact (no_later_copy k s late (fun i l u => run i l (by omega))).elim
  by_cases cross : right k+1 < s+len
  · have := run (right k+1) (by omega) cross
    have := H.jump
    omega
  omega

end Frontier

-- Separation.lean
namespace Frontier
open OMA.S_oeis_a335898

def width (k : ℕ) := right k - left k

theorem width_lower (k : ℕ) : 121 ≤ width k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hv := (all_bands k).big
    have hw := width_step k
    unfold width at *
    have := Nat.mul_le_mul (show 16 ≤ 2*level k by omega)
      (show 120 ≤ right k-left k-1 by omega)
    omega

theorem width_precise (k : ℕ) :
    2*level k * width k ≤ width (k+1) + 1 := by
  have H := all_bands k
  have := H.wide
  have e : left (k+1) ≤ 2*level k*(left k+1)+1 := by
    have hv := H.big
    have l := (geometry H).2.2.1
    rw [left, lastLow]
    unfold stop at l
    omega
  have eq : 2*level k*width k + 2*level k*(left k+1) = right (k+1) := by
    rw [← Nat.mul_add, width, show right k-left k+(left k+1)=right k+1 by omega, right]
  unfold width at *
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem separation_table : ∀ i : Fin 112, 1 ≤ i.val →
    ∃ j : Fin 16, (pref 124).getD (i.val+j.val) 0 ≠ (pref 124).getD i.val 0 := by
  decide +kernel

theorem small_run {s len d : ℕ} (hs : 1 ≤ s) (hd : d < 8) (h : Run d s len) :
    len ≤ 15 := by
  by_contra! hl
  have h0 := h s le_rfl (by omega)
  by_cases hi : s < 112
  · obtain ⟨j,hj⟩ := separation_table ⟨s,hi⟩ hs
    change (pref 124).getD (s+j.val) 0 ≠ (pref 124).getD s 0 at hj
    rw [access (by omega : s+j.val < 124+3),access (by omega : s < 124+3),h0,
      h _ (by omega) (by omega)] at hj
    exact hj rfl
  · have hb := tail_bound 0 s (show 111 < s by omega)
    change 8 ≤ a s at hb
    omega

/-- Below v, every block has at most 15/121 of the length of the central v-block.
The constant is sharp at v=8. The step is strict. -/
theorem separation (k d s len : ℕ) (hs : 1 ≤ s) (hd : d < level k) (h : Run d s len) :
    121*len ≤ 15*width k ∧ (0 < k → 121*len < 15*width k) := by
  induction k generalizing d s len with
  | zero =>
    have l := small_run hs (show d < 8 from hd) h
    change 121*len ≤ 15*121 ∧ (0 < 0 → 121*len < 15*121)
    omega
  | succ k ih =>
    suffices H : 121*len < 15*width (k+1) from ⟨H.le,fun _ => H⟩
    by_cases small : len ≤ 3
    · have := width_lower (k+1)
      omega
    have d2 : 2 ≤ d := by
      have e := h (s+2) (by omega) (by omega)
      have := (valid (s+2) (by omega)).2.2 (by omega)
      omega
    let u := a ((s+1)/d)
    have eq : d = 2*u := four_equal s d hs d2 (h _ (by omega) (by omega))
      (h _ (by omega) (by omega)) (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    rw [next_level] at hd
    let z := 15*width k/121
    have size : len ≤ d*z+3 := by
      by_contra! big
      have hh : Run (2*u) s len := eq ▸ h
      have sub := project_run (v := u) (m := z+1) (by omega) hs (by
        rw [Nat.add_sub_cancel,← eq]
        omega) hh
      have pos : 1 ≤ (s+1)/(2*u) := by
        have vv := (valid s hs).2.1
        rw [h s le_rfl (by omega)] at vv
        exact Nat.div_pos (by omega) (by omega)
      have res := (ih u _ (z+1) pos (by omega) sub).1
      unfold z at res
      omega
    have ub : 121*z ≤ 15*width k := by unfold z; omega
    have prod := Nat.mul_le_mul_left d ub
    have dlt := Nat.mul_le_mul_right (width k) (show d+2 ≤ 2*level k by omega)
    rw [Nat.add_mul] at dlt
    rw [← Nat.mul_assoc,Nat.mul_comm d 121,Nat.mul_assoc,← Nat.mul_assoc d 15,
        Nat.mul_comm d 15,Nat.mul_assoc] at prod
    have := width_precise k
    have := width_lower k
    omega

set_option maxHeartbeats 1000000 in
theorem attained : Run 4 14 15 ∧ 121*15 = 15*width 0 := by
  have table : ∀ j : Fin 29, 14 ≤ j.val → (pref 26).getD j.val 0 = 4 := by decide +kernel
  constructor
  · intro i h hi
    rw [← access (k := 26) (by omega : i < 26+3)]
    exact table ⟨i,by omega⟩ h
  · rfl

end Frontier

-- Decay.lean
namespace Frontier
open OMA.S_oeis_a335898

/-- A rational constant p/q (q positive) works exactly when p/q ≥ 15/121. -/
theorem optimal (p q : ℕ) (_hq : 0 < q) :
    (∀ k d s len : ℕ, 1 ≤ s → d < level k → Run d s len → q * len ≤ p * width k) ↔
      15*q ≤ 121*p := by
  constructor
  · intro h
    have c := h 0 4 14 15 (by decide) (by decide) attained.1
    change q*15 ≤ p*121 at c
    omega
  · intro h k d s len hs hd hr
    have h1 := Nat.mul_le_mul_left q (separation k d s len hs hd hr).1
    have h2 := Nat.mul_le_mul_right (width k) h
    have c : 121*(q*len) ≤ 121*(p*width k) := by
      calc
        _ = q*(121*len) := by ring
        _ ≤ q*(15*width k) := h1
        _ = 15*q*width k := by ring
        _ ≤ 121*p*width k := h2
        _ = _ := by ring
    omega

theorem padded_step (k : ℕ) :
    2*level k * (width k - 1) ≤ width (k+1) - 1 := by
  have hv := (all_bands k).big
  have hw := width_lower k
  have eq : 2*level k * (width k - 1) + 2*level k = 2*level k * width k := by
    rw [← Nat.mul_succ,show (width k - 1).succ = width k by omega]
  have := width_precise k
  omega

theorem room_for_small (k : ℕ) : 6*(k+1)*level k ≤ width k - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hv := (all_bands k).big
    have z := Nat.mul_le_mul_left (6*(k+1)) hv
    have low : 6*(k+1+1) ≤ width k-1 := by omega
    rw [next_level,Nat.mul_comm (6*(k+1+1))]
    exact (Nat.mul_le_mul_left _ low).trans (padded_step k)

theorem long_even {d s len : ℕ} (hs : 1 ≤ s) (hl : 4 ≤ len) (h : Run d s len) :
    ∃ u : ℕ, 1 ≤ u ∧ d = 2*u := by
  have hi := (valid (s+2) (by omega)).2.2 (by omega)
  rw [h _ (by omega) (by omega)] at hi
  have he := four_equal s d hs hi (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
  exact ⟨_,by exact (show 1 ≤ a ((s+1)/d) by omega),he⟩

/-- A block at height 2u projects with a multiplicative bound after padding by 3. -/
theorem padded_project {u s len : ℕ} (hu : 1 ≤ u) (hs : 1 ≤ s) (hl : 4 ≤ len)
    (h : Run (2*u) s len) :
    ∃ p m : ℕ, 1 ≤ p ∧ Run u p m ∧ len+3 ≤ 2*u*(m+3) := by
  let d := 2*u
  have hd : 2 ≤ d := by unfold d; omega
  let m := (len-4)/d + 1
  have low : d*(m-1)+4 ≤ len := by
    unfold m
    rw [Nat.add_sub_cancel,Nat.mul_comm]
    have := Nat.div_mul_le_self (len-4) d
    omega
  have hi : len+3 ≤ d*(m+3) := by
    have L : (len-4)/d < m := by unfold m; omega
    have e := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp L
    rw [Nat.mul_add, Nat.mul_comm d m]
    omega
  have pos : 1 ≤ (s+1)/(2*u) := by
    have := (valid s hs).2.1
    rw [h s le_rfl (by omega)] at this
    exact Nat.div_pos (by omega) (by omega)
  exact ⟨_,m,pos,project_run hu hs low h,hi⟩

theorem weighted_step (v u k : ℕ) (hu : u < v) :
    (2*v+(k+1)*(2*v-2*u))*(2*u) ≤ 2*(2*v)*(v+k*(v-u)) := by
  let g := v-u
  have eq : v = u+g := by unfold g; omega
  have eq' : 2*v-2*u = 2*g := by omega
  rw [eq',show v-u=g from rfl,eq]
  have e : 2*(2*(u+g))*(u+g+k*g) =
      (2*(u+g)+(k+1)*(2*g))*(2*u) + 4*(k+1)*g*g := by ring
  omega

/-- The gap v-d is unchanged as a fraction of v under projection. -/
theorem weighted (k d s len : ℕ) (hs : 1 ≤ s) (hd : d < level k) (h : Run d s len) :
    (level k + k*(level k-d))*(len+3) ≤ (level k-d)*(width k-1) := by
  induction k generalizing d s len with
  | zero =>
    have ub := small_run hs (show d < 8 from hd) h
    change d < 8 at hd
    change (8+0*(8-d))*(len+3) ≤ (8-d)*(121-1)
    by_cases hl : 4 ≤ len
    · obtain ⟨u,_,e⟩ := long_even hs hl h
      omega
    · omega
  | succ k ih =>
    by_cases hl : len ≤ 3
    · have e : level (k+1)+(k+1)*(level (k+1)-d) ≤ (k+1+1)*level (k+1) := by
        have := Nat.mul_le_mul_left (k+1) (Nat.sub_le (level (k+1)) d)
        rw [Nat.succ_mul (k+1) (level (k+1))]
        omega
      have ub := Nat.mul_le_mul e (show len+3 ≤ 6 by omega)
      rw [Nat.mul_comm _ 6,← Nat.mul_assoc] at ub
      exact (ub.trans (room_for_small (k+1))).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    · obtain ⟨u,hu,rfl⟩ := long_even hs (by omega) h
      obtain ⟨p,m,hp,hm,size⟩ := padded_project hu hs (by omega) h
      rw [next_level] at hd ⊢
      have sub := ih u p m hp (by omega) hm
      have eq : 2*level k-2*u = 2*(level k-u) := by omega
      calc
        _ ≤ (2*level k+(k+1)*(2*level k-2*u))*(2*u*(m+3)) := Nat.mul_le_mul_left _ size
        _ = (2*level k+(k+1)*(2*level k-2*u))*(2*u)*(m+3) := by ring
        _ ≤ 2*(2*level k)*(level k+k*(level k-u))*(m+3) :=
          Nat.mul_le_mul_right _ (weighted_step _ _ k (by omega))
        _ = 2*(2*level k)*((level k+k*(level k-u))*(m+3)) := by ring
        _ ≤ 2*(2*level k)*((level k-u)*(width k-1)) := Nat.mul_le_mul_left _ sub
        _ = 2*(level k-u)*(2*level k*(width k-1)) := by ring
        _ ≤ 2*(level k-u)*(width (k+1)-1) := Nat.mul_le_mul_left _ (padded_step k)
        _ = _ := by rw [eq]

/-- Quantitative uniform decay over every smaller height. -/
theorem decay (k d s len : ℕ) (hs : 1 ≤ s) (hd : d < level k) (h : Run d s len) :
    (k+1)*(len+3) < width k := by
  have e : (level k-d)*(k+1) ≤ level k+k*(level k-d) := by
    rw [Nat.mul_succ,Nat.mul_comm _ k]; omega
  have ub := (Nat.mul_le_mul_right (len+3) e).trans (weighted k d s len hs hd h)
  rw [Nat.mul_assoc] at ub
  have l := Nat.le_of_mul_le_mul_left ub (by omega)
  have := width_lower k
  omega

end Frontier

-- Audit.lean
#print OMA.S_oeis_a335898.Goal
#print axioms Frontier.length_pref
#print axioms Frontier.stable
#print axioms Frontier.access
#print axioms Frontier.q_le
#print axioms Frontier.recurrence
#print axioms Frontier.rec_two
#print axioms Frontier.init_table
#print axioms Frontier.init_band
#print axioms Frontier.extend
#print axioms Frontier.geometry
#print axioms Frontier.sample
#print axioms Frontier.wave
#print axioms Frontier.edge
#print axioms Frontier.advance
#print axioms Frontier.next_level
#print axioms Frontier.all_bands
#print axioms Frontier.left_increases
#print axioms Frontier.left_mono
#print axioms Frontier.tail_local
#print axioms Frontier.tail_bound
#print axioms Frontier.last_exit
#print axioms Frontier.exact_right
#print axioms Frontier.mersenne_hits
#print axioms Frontier.terminal_pattern
#print axioms Frontier.interior_location
#print axioms Frontier.small_hits
#print axioms Frontier.dyadic_cover
#print axioms Frontier.goal_iff_interior
#print axioms Frontier.valid
#print axioms Frontier.valid_index
#print axioms Frontier.four_equal
#print axioms Frontier.odd_run_limit
#print axioms Frontier.sharp_odd_run
#print axioms Frontier.project_run
#print axioms Frontier.rare_table
#print axioms Frontier.rare_four
#print axioms Frontier.width_step
#print axioms Frontier.no_later_copy
#print axioms Frontier.unique_longest
#print axioms Frontier.width_lower
#print axioms Frontier.width_precise
#print axioms Frontier.separation_table
#print axioms Frontier.small_run
#print axioms Frontier.separation
#print axioms Frontier.attained
#print axioms Frontier.optimal
#print axioms Frontier.padded_step
#print axioms Frontier.room_for_small
#print axioms Frontier.long_even
#print axioms Frontier.padded_project
#print axioms Frontier.weighted_step
#print axioms Frontier.weighted
#print axioms Frontier.decay
