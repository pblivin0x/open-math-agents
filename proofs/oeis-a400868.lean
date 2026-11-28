import OMAStatements.S_oeis_a400868

/-! Counterexample to the loser-first conjecture A400868. Each card lies in one
of eight successive rank classes. After four turns their two ordered class lists
repeat every twenty turns, with strictly different classes on every comparison.
The projection therefore reproduces the concrete game at every future turn. -/

namespace War128
open OMA.S_oeis_a400868

def deal : Position :=
  ([
    103,124,104,125,7,88,23,115,75,89,90,116,1,8,24,91,
    9,25,51,117,26,76,52,92,10,93,27,118,77,94,95,119,
    2,11,28,96,12,29,53,120,30,78,54,97,13,98,31,121,
    79,99,100,122,3,14,32,101,15,33,55,123,34,80,56,102], [
    16,35,81,105,4,36,17,57,37,58,18,38,39,59,60,82,
    40,61,83,106,62,107,108,126,5,41,19,63,42,64,20,43,
    44,65,66,84,45,67,85,109,68,110,111,127,6,46,21,69,
    47,70,22,48,49,71,72,86,50,73,87,112,74,113,114,128])

private def bump (cut x : ℕ) : ℕ := if cut < x then 1 else 0
private theorem bump_mono (cut : ℕ) {a b : ℕ} (h : a ≤ b) : bump cut a ≤ bump cut b := by
  unfold bump
  split <;> split <;> omega

private def color (x : ℕ) : ℕ := bump 6 x + bump 22 x + bump 50 x + bump 74 x + bump 87 x + bump 114 x + bump 125 x
private abbrev Increasing (f : ℕ → ℕ) := ∀ ⦃a b : ℕ⦄, a ≤ b → f a ≤ f b

private theorem color_mono : Increasing color := fun _ _ h => (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bump_mono 6 h) (bump_mono 22 h)) (bump_mono 50 h)) (bump_mono 74 h)) (bump_mono 87 h)) (bump_mono 114 h)) (bump_mono 125 h))

private def paint (f : ℕ → ℕ) (s : Position) : Position := (s.1.map f, s.2.map f)
private def strictTurn (s : Position) : Prop := s.1.headD 0 ≠ s.2.headD 0 ∧ live s = true

private theorem lt_iff_paint_lt {f : ℕ → ℕ} (hf : Increasing f) {a b : ℕ}
    (hne : f a ≠ f b) : b < a ↔ f b < f a := by
  constructor
  · intro h
    exact lt_of_le_of_ne (hf (Nat.le_of_lt h)) hne.symm
  · intro h
    exact lt_of_not_ge (fun hab => (not_lt_of_ge (hf hab)) h)

private theorem paint_move (f : ℕ → ℕ) (hf : Increasing f) (s : Position)
    (h : strictTurn (paint f s)) : paint f (move s) = move (paint f s) := by
  rcases s with ⟨xs, ys⟩
  cases xs with
  | nil => simp [strictTurn, paint, live] at h
  | cons a as =>
    cases ys with
    | nil => simp [strictTurn, paint, live] at h
    | cons b bs =>
      have hne : f a ≠ f b := h.1
      by_cases hw : b < a
      · have hc := (lt_iff_paint_lt hf hne).mp hw
        simp [move, paint, hw, hc]
      · have hc : ¬f b < f a := fun hlt => hw ((lt_iff_paint_lt hf hne).mpr hlt)
        simp [move, paint, hw, hc]

private theorem paint_after (f : ℕ → ℕ) (hf : Increasing f) (d : Position) (t : ℕ)
    (h : ∀ j < t, strictTurn (after j (paint f d))) :
    paint f (after t d) = after t (paint f d) := by
  induction t generalizing d with
  | zero => rfl
  | succ t ih =>
    have first : strictTurn (paint f d) := h 0 (Nat.zero_lt_succ t)
    have hm := paint_move f hf d first
    change paint f (after t (move d)) = after t (move (paint f d))
    rw [← hm]
    apply ih
    intro j hj
    rw [hm]
    exact h (j+1) (Nat.succ_lt_succ hj)


private theorem after_add (s : Position) (a b : ℕ) :
    after (a+b) s = after b (after a s) := by
  induction a generalizing s with
  | zero => simp [after]
  | succ a ih => simpa [Nat.succ_add, after] using ih (move s)

private def origin := paint color deal
private def cycle := after 4 origin

private theorem prehistory : ∀ i : Fin 4,
    (after i.val origin).1.headD 0 ≠ (after i.val origin).2.headD 0 ∧
    live (after i.val origin) = true := by decide

private theorem strict_lap : ∀ i : Fin 20,
    (after i.val cycle).1.headD 0 ≠ (after i.val cycle).2.headD 0 ∧
    live (after i.val cycle) = true := by decide

private theorem lap : after 20 cycle = cycle := by decide

private theorem laps (k : ℕ) : after (20*k) cycle = cycle := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, after_add, ih, lap]

private theorem always_strict (t : ℕ) : strictTurn (after t origin) := by
  by_cases h : t < 4
  · exact prehistory ⟨t,h⟩
  · let q := (t-4)/20
    let r := (t-4)%20
    have split : t = 4 + (20*q+r) := by dsimp [q,r]; omega
    rw [split, after_add]
    change strictTurn (after (20*q+r) cycle)
    rw [after_add, laps]
    exact strict_lap ⟨r, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 10000 in
theorem ordinary_deal : ordinary 128 deal := by unfold ordinary; decide

theorem endless_deal : endless deal := by
  intro t
  have hp := paint_after color color_mono deal t (fun j _ => always_strict j)
  have hl := (always_strict t).2
  change live (after t (paint color deal)) = true at hl
  rw [← hp] at hl
  simpa [paint, live] using hl

end War128

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a400868.main) := by
  intro h
  exact (h 128 (by decide)).2 ⟨7, by decide⟩ ⟨War128.deal, War128.ordinary_deal, War128.endless_deal⟩
