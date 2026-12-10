-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation

open private D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.Letter
  D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.Letter.flip
  D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.addedCovers
  D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.covers
  D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.suffixSwap
  D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.ehrhartPolynomial
  D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.ehrhartPolynomial_eq
  from D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation

open D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation

private def encodeLetter : Letter → EhrhartSuffixSwap.Letter
  | .L => .L
  | .R => .R

private theorem encodeSwap (w : List Letter) (i : ℕ) :
    EhrhartSuffixSwap.swap (w.map encodeLetter) i = (suffixSwap w i).map encodeLetter := by
  have flipCommutes : EhrhartSuffixSwap.Letter.flip ∘ encodeLetter = encodeLetter ∘ Letter.flip := by
    funext a
    cases a <;> rfl
  simp only [EhrhartSuffixSwap.swap, suffixSwap, List.map_append, List.take_map, List.drop_map,
    List.map_map, flipCommutes]

private theorem encodeAddedCovers (w : List Letter) (n : ℕ) (previous : Option Letter) :
    EhrhartSuffixSwap.addedCovers n (previous.map encodeLetter) (w.map encodeLetter) =
      addedCovers n previous w := by
  induction w generalizing n previous with
  | nil => rfl
  | cons a rest ih =>
    have tail :
        EhrhartSuffixSwap.addedCovers (n + 1) (some (encodeLetter a)) (rest.map encodeLetter) =
          addedCovers (n + 1) (some a) rest :=
      ih (n + 1) (some a)
    cases previous with
    | none =>
      cases a <;> simp_all [EhrhartSuffixSwap.addedCovers, addedCovers, encodeLetter]
    | some b =>
      cases a <;> cases b <;> simp_all [EhrhartSuffixSwap.addedCovers, addedCovers, encodeLetter]

private theorem encodePolynomial (w : List Letter) :
    EhrhartSuffixSwap.polynomial (w.map encodeLetter) = ehrhartPolynomial (covers w) := by
  have hCovers : EhrhartSuffixSwap.addedCovers 1 none (w.map encodeLetter) = addedCovers 1 none w :=
    encodeAddedCovers w 1 none
  rw [EhrhartSuffixSwap.polynomial, List.length_map, EhrhartSuffixSwap.coverLabels, hCovers,
    ehrhartPolynomial_eq] <;> rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation.result
  intro w i k hLower hUpper hk
  have hEncodedUpper : i ≤ (w.map encodeLetter).length + 1 := by
    simpa only [List.length_map] using hUpper
  simpa only [encodeSwap, encodePolynomial] using h (w.map encodeLetter) i k hLower hEncodedUpper hk
