import OMAStatements.S_oeis_a400411
import Mathlib.Tactic

/-! Counterexample to Okwor's deck-size conjecture (6.14), the first conjecture in A400411.
The period of 2160 satisfies the separate divisibility conjecture (6.9).
Discovered by @pblivin0x with Codex using a symbolic search over winner schedules. -/

open OMA.S_oeis_a400411

private def deal34 : Position := ([18, 14, 10, 6, 3, 29, 20, 28, 16, 19, 12, 15, 8, 11, 4, 7, 1], [22, 31, 24, 33, 26, 21, 17, 30, 13, 23, 9, 32, 5, 25, 2, 34, 27])
private def cycle34 : Position := ([29, 20, 28, 16, 19, 12, 15, 8, 11, 4, 7, 1], [21, 17, 30, 13, 23, 9, 32, 5, 25, 2, 34, 27, 22, 18, 31, 14, 24, 10, 33, 6, 26, 3])

private theorem reachable34 : after 5 deal34 = cycle34 := by decide

private theorem irregular34 : ¬spiveyType cycle34 := by
  rintro ⟨k, uniform⟩
  have one : completeRun cycle34 1 1 := by unfold completeRun; decide
  have two : completeRun cycle34 9 2 := by unfold completeRun; decide
  have h1 := uniform 1 1 one
  have h2 := uniform 9 2 two
  omega

private theorem unlisted34 : ¬listedSize 34 := by
  rintro ⟨m, v, _, hm, hv, eqn⟩
  rcases v with _ | v
  · omega
  rcases v with _ | v
  · norm_num at eqn
    omega
  · have h : 4 ∣ (34 : ℕ) := ⟨m * 2^v, by rw [eqn]; ring⟩
    exact (by decide : ¬4 ∣ (34 : ℕ)) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem returns34 : returns cycle34 2160 := by
  unfold returns
  exact ⟨by decide, by decide, by decide⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a400411.main) := by
  intro both
  have ordinary34 : ordinary 34 deal34 := by unfold ordinary legal; decide
  have size := both.1 34 deal34 5 2160 ordinary34
  rw [reachable34] at size
  exact unlisted34 (size returns34 irregular34)
