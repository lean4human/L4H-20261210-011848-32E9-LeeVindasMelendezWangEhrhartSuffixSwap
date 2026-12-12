-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation

open private D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.snake
  D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.ladder
  D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.covers
  D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.countPolynomial
  D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.topCoeff
  D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.snake_count
  D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.ladder_count
  from D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation

open D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation

set_option autoImplicit false

private def snakeWord : List EhrhartSuffixSwap.Letter :=
  [EhrhartSuffixSwap.Letter.R, EhrhartSuffixSwap.Letter.L]

private def ladderWord : List EhrhartSuffixSwap.Letter :=
  [EhrhartSuffixSwap.Letter.R, EhrhartSuffixSwap.Letter.R]

private theorem snakeWordCoeff :
    (EhrhartSuffixSwap.polynomial snakeWord).coeff 8 = (12 : ℚ) / (8 : ℕ).factorial := by
  change (countPolynomial (d := 8) (covers snake)).coeff 8 = _
  rw [topCoeff, snake_count]

private theorem ladderWordCoeff :
    (EhrhartSuffixSwap.polynomial ladderWord).coeff 8 = (14 : ℚ) / (8 : ℕ).factorial := by
  change (countPolynomial (d := 8) (covers ladder)).coeff 8 = _
  rw [topCoeff, ladder_count]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have comparison := h snakeWord 3 8 (by decide) (by decide) (by decide)
  have swapAtThree : EhrhartSuffixSwap.swap snakeWord 3 = ladderWord := rfl
  rw [swapAtThree, ladderWordCoeff, snakeWordCoeff] at comparison
  norm_num at comparison
