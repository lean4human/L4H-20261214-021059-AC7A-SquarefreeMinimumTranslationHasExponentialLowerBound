import Target
import SquarefreeTranslate.Recurrence
import SquarefreeTranslate.LowerBound

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨N, hN, hbound⟩ := SquarefreeTranslate.eventual_exp_lower_bound
  refine ⟨1/8, by norm_num, N, hN, fun n hn => ?_⟩
  classical
  let h := SquarefreeTranslate.admissible_exists n
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hs => Nat.find_min' h hs, hbound n hn _ (Nat.find_spec h)⟩
