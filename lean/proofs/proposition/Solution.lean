import Target

private theorem beurling_products_eq :
    Set.range (fun k : ℕ →₀ ℕ => k.prod (fun i e => ((i + 2 : ℕ) : ℝ) ^ e)) =
      (fun n : ℕ => (n : ℝ)) '' {n : ℕ | 0 < n} := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    let n : ℕ := k.prod (fun i e => (i + 2) ^ e)
    have hn : 0 < n := by
      dsimp [n, Finsupp.prod]
      apply Finset.prod_pos
      intro i hi
      exact pow_pos (by omega) _
    refine ⟨n, hn, ?_⟩
    simp only [n, Finsupp.prod, Nat.cast_prod, Nat.cast_pow]
  · rintro ⟨n, hn, rfl⟩
    cases n with
    | zero => simp at hn
    | succ n =>
      cases n with
      | zero =>
        refine ⟨0, ?_⟩
        simp [Finsupp.prod]
      | succ m =>
        refine ⟨Finsupp.single m 1, ?_⟩
        simp [Finsupp.prod_single_index]
        ring

private theorem beurling_count (x : ℝ) :
    ({y : ℝ | y ∈ Set.range (fun k : ℕ →₀ ℕ =>
      k.prod (fun i e => ((i + 2 : ℕ) : ℝ) ^ e)) ∧ y < x} : Set ℝ).ncard =
      ⌈x⌉₊ - 1 := by
  have hs : {y : ℝ | y ∈ Set.range (fun k : ℕ →₀ ℕ =>
      k.prod (fun i e => ((i + 2 : ℕ) : ℝ) ^ e)) ∧ y < x} =
      (fun n : ℕ => (n : ℝ)) '' Set.Ico 1 ⌈x⌉₊ := by
    ext y
    simp only [beurling_products_eq, Set.mem_ofPred_eq, Set.mem_image,
      Set.mem_Ico, Nat.lt_ceil]
    aesop
  rw [hs, Set.ncard_image_of_injective _ (Nat.cast_injective :
    Function.Injective (fun n : ℕ => (n : ℝ))), Set.ncard_Ico_nat]

private theorem beurling_error_small :
    Asymptotics.IsLittleO Filter.atTop
      (fun x : ℝ => (({y : ℝ | y ∈ Set.range (fun k : ℕ →₀ ℕ =>
        k.prod (fun i e => ((i + 2 : ℕ) : ℝ) ^ e)) ∧ y < x} : Set ℝ).ncard : ℝ) - x)
      Real.log := by
  have hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (norm ∘ (fun x : ℝ => ((⌈x⌉₊ - 1 : ℕ) : ℝ) - x)) := by
    refine ⟨1, (Filter.eventually_ge_atTop (1 : ℝ)).mono ?_⟩
    intro x hx
    have hceil : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
    have hlow : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have hupp : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    have heq : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hceil]
      norm_num
    change |((⌈x⌉₊ - 1 : ℕ) : ℝ) - x| ≤ 1
    rw [heq, abs_le]
    constructor <;> linarith
  have hbig : (fun x : ℝ => ((⌈x⌉₊ - 1 : ℕ) : ℝ) - x) =O[Filter.atTop]
      (fun _ : ℝ => (1 : ℝ)) := hb.isBigO_const (by norm_num)
  have hsmall := hbig.trans_isLittleO (Real.isLittleO_const_log_atTop (c := 1))
  exact hsmall.congr_left (fun x => by rw [beurling_count])

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hcontra := h (fun n : ℕ => ((n + 2 : ℕ) : ℝ))
    (by intro n; exact_mod_cast (show 1 < n + 2 by omega))
    (by
      intro m n h
      change ((m + 2 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ)
      exact_mod_cast Nat.add_lt_add_right h 2)
    (by
      apply Filter.tendsto_atTop.2
      intro b
      refine (Filter.eventually_ge_atTop ⌈b⌉₊).mono ?_
      intro n hn
      have : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
      exact this.trans (by exact_mod_cast (show ⌈b⌉₊ ≤ n + 2 by omega)))
    (by simpa using beurling_error_small)
  have h2 := hcontra 2
  norm_num [Nat.nth_prime_two_eq_five] at h2
