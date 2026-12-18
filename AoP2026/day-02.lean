module

/--
Show that alternating sums of sublists over all sublists
only depend on L[0] for a list L
-/

-- Constructing all sublists
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (x :: ·)

-- Alternating sums over lists
def altSum : List Int → Int
  | [] => 0
  | x :: xs => x - altSum xs

-- Lemma from mathlib
theorem add_add_add_comm (a b c d : Int) : a + b + (c + d) = a + c + (b + d) := by
  simp only [Int.add_left_comm, Int.add_assoc]

-- len(subsets) = 2^|xs|
theorem subs_length {α : Type} (xs : List α) :
    (subs xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [subs]
    rw [List.length_append, List.length_map]
    rw [ih]
    rw [List.length_cons]
    rw [Nat.pow_succ, Nat.mul_two]

-- Challenges

-- The sum of alternating sums of x ∷ xs only depends on x
theorem altSum_subs (x : Int) (xs : List Int) :
    ((subs (x :: xs)).map altSum).sum = x * 2 ^ xs.length := by
  induction xs generalizing x with
  | nil => simp [subs.eq_def, altSum]
  | cons x' xs ih =>
      expose_names
      have : subs (x :: x' :: xs) = subs (x' :: xs) ++ (subs (x' :: xs)).map (x :: ·) := by
        exact List.toList_toArray
      simp [this]
      rw [ih x']
      -- done
      have pa : ∀ l : List (List Int), List.map (altSum ∘ fun x_1 ↦ x :: x_1) l = List.map (x - altSum ·) l := by
        sorry
      -- have pa : ∀ l : List Int, ∀ f g : Int → Int, List.map (f ∘ g) l = List.map f (List.map g l) := by
        -- exact fun l f g ↦ Eq.symm List.map_map
      rw [pa]
      replace pa : ∀ l : List (List Int), List.map (x - altSum ·) l = List.map (x - ·) (List.map altSum l) := by
        sorry
      rw [pa]
      done
      replace pa : ∀ l : List Int, (List.map (x - ·) l).sum = (List.map (fun _ ↦ x) l).sum - l.sum := by
        sorry
      rw [pa]
      done
      -- have pa : ∀ l : List Int, ∀ f g : Int → Int, List.map (f ∘ g) l = List.map f (List.map g l) := by
      --   exact fun l f g ↦ Eq.symm List.map_map
      simp [ih x']
      done
      rw [subs.eq_def]
      done
      simp [List.map.eq_2]
      done
      sorry
