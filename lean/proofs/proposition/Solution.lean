-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation
import Batteries.Tactic.OpenPrivate

open D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation

open private snake ladder covers countPolynomial topCoeff snake_count ladder_count
  from D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation

private def snakeWord : List EhrhartSuffixSwap.Letter :=
  [EhrhartSuffixSwap.Letter.R, EhrhartSuffixSwap.Letter.L]

private def ladderWord : List EhrhartSuffixSwap.Letter :=
  [EhrhartSuffixSwap.Letter.R, EhrhartSuffixSwap.Letter.R]

private theorem snakeWordCoeff :
    (EhrhartSuffixSwap.polynomial snakeWord).coeff 8 = (12 : ℚ) / (8 : ℕ).factorial := by
  have h := topCoeff (covers snake)
  erw [snake_count] at h
  exact_mod_cast h

private theorem ladderWordCoeff :
    (EhrhartSuffixSwap.polynomial ladderWord).coeff 8 = (14 : ℚ) / (8 : ℕ).factorial := by
  have h := topCoeff (covers ladder)
  erw [ladder_count] at h
  exact_mod_cast h

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have comparison := h snakeWord 3 8 (by decide) (by decide) (by decide)
  have swapAtThree : EhrhartSuffixSwap.swap snakeWord 3 = ladderWord := rfl
  rw [swapAtThree, ladderWordCoeff, snakeWordCoeff] at comparison
  norm_num at comparison
