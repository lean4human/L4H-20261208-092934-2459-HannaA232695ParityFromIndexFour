-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S1.Recurrence.Residue.HannaA232695Congruences

open PowerSeries
open D5.S1.Recurrence.Invariants.UnitReversionSquareParity (Agree agree_X agree_pow)
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (agree_subst)
open D5.S1.Recurrence.Invariants.PowerSeriesNormalizedContraction (exists_unique_fixed)

private noncomputable def hannaA232695Step (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun
    | 0 => 1
    | n + 1 => coeff n (A.subst (X * (PowerSeries.derivative (R := ℚ) A) ^ 5)) / (n + 1)

private theorem hannaA232695SolutionIffFixed (A : PowerSeries ℚ) :
    hannaA232695IsSolution A ↔ A = hannaA232695Step A := by
  constructor
  · rintro ⟨h0, hEq⟩
    ext n
    cases n with
    | zero => simpa [hannaA232695Step] using h0
    | succ n =>
      have h := congrArg (coeff n) hEq
      rw [coeff_derivative] at h
      simpa [hannaA232695Step] using (eq_div_iff (by positivity : (n : ℚ) + 1 ≠ 0)).2 h
  · intro hFix
    refine ⟨?_, ?_⟩
    · simpa [hannaA232695Step] using congrArg constantCoeff hFix
    · ext n
      have h := congrArg (coeff (n + 1)) hFix
      simp only [hannaA232695Step, coeff_mk] at h
      rw [coeff_derivative]
      exact (eq_div_iff (by positivity : (n : ℚ) + 1 ≠ 0)).1 h

private theorem hannaA232695StepAgree {d : ℕ} {A B : PowerSeries ℚ}
    (hd : 1 ≤ d) (h : Agree d A B) :
    Agree (d + 1) (hannaA232695Step A) (hannaA232695Step B) := by
  have hDeriv : Agree (d - 1) (PowerSeries.derivative (R := ℚ) A)
      (PowerSeries.derivative (R := ℚ) B) := by
    intro n hn
    rw [coeff_derivative, coeff_derivative, h (n + 1) (by omega)]
  have hInner := agree_X (agree_pow hDeriv 5)
  rw [Nat.sub_add_cancel hd] at hInner
  have hRhs := agree_subst (by simp) (by simp) h hInner
  intro n hn
  cases n with
  | zero => simp only [hannaA232695Step, coeff_mk]
  | succ n => simp only [hannaA232695Step, coeff_mk, hRhs n (by omega)]

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨A, _, hFix, hUnique⟩ :=
    exists_unique_fixed hannaA232695Step
      (by intro B _; simp [hannaA232695Step])
      (fun hd _ _ h => hannaA232695StepAgree hd h)
  have hA := (hannaA232695SolutionIffFixed A).2 hFix
  refine ⟨A, hA, fun B hB => hUnique B hB.1 ((hannaA232695SolutionIffFixed B).1 hB), ?_⟩
  obtain ⟨a, ha, _, hEven⟩ :=
    D5.S1.Recurrence.Residue.HannaA232695Congruences.result A hA
  exact ⟨a, ha, hEven⟩
