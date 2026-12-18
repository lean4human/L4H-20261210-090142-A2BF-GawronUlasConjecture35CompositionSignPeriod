import Mathlib
import Target

private noncomputable def compCount (m i n : ℕ) : ℕ :=
  Nat.card {parts : Fin i → Fin m //
    (Finset.univ.sum fun j : Fin i => (parts j).val + 1) = n}

private noncomputable def weightedSumFn (m k n : ℕ) : ℤ :=
  (Finset.range (n + 1)).sum fun i : ℕ =>
    (-1 : ℤ) ^ i * (i : ℤ) ^ k * (compCount m i n : ℤ)

private noncomputable def signAtFn (m k n : ℕ) : ℤ :=
  Int.sign ((-1 : ℤ) ^ n * weightedSumFn m k n)

private lemma add_one_mod_eq (a p : ℕ) : (a + 1) % p = (a % p + 1) % p := by
  rw [Nat.add_mod a 1 p, Nat.add_mod (a % p) 1 p, Nat.mod_mod a p]

private lemma card_eq_zero_of_isEmpty_fintype {α : Type*} [Fintype α] (h : IsEmpty α) :
    Nat.card α = 0 := by
  rw [Nat.card_eq_fintype_card]
  exact @Fintype.card_eq_zero α _ h

private lemma compCount_zero (m n : ℕ) :
    compCount m 0 n = if n = 0 then 1 else 0 := by
  unfold compCount
  split_ifs with hn
  · subst hn
    have huniq : Unique {parts : Fin 0 → Fin m //
        (Finset.univ.sum fun j : Fin 0 => (parts j).val + 1) = 0} :=
      { default := ⟨Fin.elim0, by simp⟩
        uniq := fun ⟨f, _⟩ => by ext j; exact Fin.elim0 j }
    exact Nat.card_unique
  · have hemp : IsEmpty {parts : Fin 0 → Fin m //
        (Finset.univ.sum fun j : Fin 0 => (parts j).val + 1) = n} :=
      ⟨fun ⟨_, h⟩ => by simp at h; exact hn h.symm⟩
    exact card_eq_zero_of_isEmpty_fintype hemp

private lemma compCount_eq_zero_of_lt {m i n : ℕ} (h : n < i) :
    compCount m i n = 0 := by
  unfold compCount
  have hemp : IsEmpty {parts : Fin i → Fin m //
      (Finset.univ.sum fun j : Fin i => (parts j).val + 1) = n} := by
    refine ⟨fun ⟨parts, hp⟩ => ?_⟩
    have hle : i ≤ Finset.univ.sum fun j : Fin i => (parts j).val + 1 := by
      calc i = Finset.univ.sum (fun _ : Fin i => 1) := by simp
        _ ≤ Finset.univ.sum (fun j : Fin i => (parts j).val + 1) :=
          Finset.sum_le_sum fun j _ => Nat.succ_le_succ (Nat.zero_le _)
    omega
  exact card_eq_zero_of_isEmpty_fintype hemp

private lemma compCount_succ (m i n : ℕ) :
    compCount m (i + 1) n =
      ∑ t ∈ Finset.range m, if t + 1 ≤ n then compCount m i (n - (t + 1)) else 0 := by
  unfold compCount
  let e : {parts : Fin (i + 1) → Fin m //
        (Finset.univ.sum fun j : Fin (i + 1) => (parts j).val + 1) = n} ≃
      Σ t : Fin m, {parts : Fin i → Fin m //
        (t.val + 1) + (Finset.univ.sum fun j : Fin i => (parts j).val + 1) = n} :=
    { toFun := fun ⟨parts, hp⟩ =>
        ⟨parts 0, ⟨fun j => parts j.succ, by
          simpa [Fin.sum_univ_succ] using hp⟩⟩
      invFun := fun ⟨t, ⟨parts, hp⟩⟩ =>
        ⟨Fin.cons t parts, by
          simpa [Fin.sum_univ_succ] using hp⟩
      left_inv := fun ⟨parts, _⟩ => by
        ext j
        exact Fin.cases rfl (fun _ => rfl) j
      right_inv := fun ⟨t, ⟨parts, _⟩⟩ => by
        ext
        · rfl
        · simp }
  rw [Nat.card_congr e, Nat.card_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ =>
    Nat.card {parts : Fin i → Fin m //
      (t + 1) + (Finset.univ.sum fun j : Fin i => (parts j).val + 1) = n}) m]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with hle
  · refine Nat.card_congr
      { toFun := fun ⟨parts, hp⟩ => ⟨parts, by omega⟩
        invFun := fun ⟨parts, hp⟩ => ⟨parts, by omega⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  · have hemp : IsEmpty {parts : Fin i → Fin m //
        (t + 1) + (Finset.univ.sum fun j : Fin i => (parts j).val + 1) = n} :=
      ⟨fun ⟨_, hp⟩ => by omega⟩
    exact card_eq_zero_of_isEmpty_fintype hemp

private def U_ps (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if 1 ≤ n ∧ n ≤ m then (-1 : ℤ) ^ (n - 1) else 0

private lemma coeff_U_ps_pow (m i n : ℕ) :
    PowerSeries.coeff n (U_ps m ^ i) =
      (-1 : ℤ) ^ n * (-1 : ℤ) ^ i * (compCount m i n : ℤ) := by
  induction i generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, compCount_zero]
    split_ifs with hn
    · subst hn; simp
    · simp
  | succ i ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hswap :
        ∑ a ∈ Finset.range (n + 1),
            PowerSeries.coeff a (U_ps m ^ i) * PowerSeries.coeff (n - a) (U_ps m) =
        ∑ b ∈ Finset.range (n + 1),
            PowerSeries.coeff (n - b) (U_ps m ^ i) * PowerSeries.coeff b (U_ps m) := by
      have href := Finset.sum_range_reflect (fun b =>
        PowerSeries.coeff (n - b) (U_ps m ^ i) * PowerSeries.coeff b (U_ps m)) (n + 1)
      rw [← href]
      refine Finset.sum_congr rfl fun a ha => ?_
      have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hsub1 : n + 1 - 1 - a = n - a := by omega
      have hsub2 : n - (n - a) = a := Nat.sub_sub_self han
      rw [hsub1, hsub2]
    rw [hswap]
    have hU : ∀ b : ℕ, PowerSeries.coeff b (U_ps m) =
        if 1 ≤ b ∧ b ≤ m then (-1 : ℤ) ^ (b - 1) else 0 := fun b => by
      simp only [U_ps, PowerSeries.coeff_mk]
    simp_rw [ih, hU]
    rw [compCount_succ, Nat.cast_sum, Finset.mul_sum]
    have hrange :
        ∑ b ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - b) * (-1 : ℤ) ^ i * (compCount m i (n - b) : ℤ) *
            (if 1 ≤ b ∧ b ≤ m then (-1 : ℤ) ^ (b - 1) else 0) =
        ∑ t ∈ Finset.range m,
          if t + 1 ≤ n then
            (-1 : ℤ) ^ (n - (t + 1)) * (-1 : ℤ) ^ i * (compCount m i (n - (t + 1)) : ℤ) *
              (-1 : ℤ) ^ t
          else 0 := by
      rw [Finset.sum_range_succ']
      simp only [show ¬ (1 ≤ 0 ∧ 0 ≤ m) by omega, ↓reduceIte, mul_zero, add_zero]
      have hmin :
          ∑ t ∈ Finset.range n,
            (-1 : ℤ) ^ (n - (t + 1)) * (-1 : ℤ) ^ i * (compCount m i (n - (t + 1)) : ℤ) *
              (if 1 ≤ t + 1 ∧ t + 1 ≤ m then (-1 : ℤ) ^ (t + 1 - 1) else 0) =
          ∑ t ∈ Finset.range (min n m),
            (-1 : ℤ) ^ (n - (t + 1)) * (-1 : ℤ) ^ i * (compCount m i (n - (t + 1)) : ℤ) *
              (-1 : ℤ) ^ t := by
        have hstep :
            ∑ t ∈ Finset.range n,
              (-1 : ℤ) ^ (n - (t + 1)) * (-1 : ℤ) ^ i * (compCount m i (n - (t + 1)) : ℤ) *
                (if 1 ≤ t + 1 ∧ t + 1 ≤ m then (-1 : ℤ) ^ (t + 1 - 1) else 0) =
            ∑ t ∈ Finset.range n,
              if 1 ≤ t + 1 ∧ t + 1 ≤ m then
                (-1 : ℤ) ^ (n - (t + 1)) * (-1 : ℤ) ^ i * (compCount m i (n - (t + 1)) : ℤ) *
                  (-1 : ℤ) ^ t
              else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs <;> simp
        rw [hstep, ← Finset.sum_filter]
        have hfilt : (Finset.range n).filter (fun t => 1 ≤ t + 1 ∧ t + 1 ≤ m) =
            Finset.range (min n m) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
          omega
        rw [hfilt]
      rw [hmin]
      have hmin2 :
          ∑ t ∈ Finset.range m,
            (if t + 1 ≤ n then
              (-1 : ℤ) ^ (n - (t + 1)) * (-1 : ℤ) ^ i * (compCount m i (n - (t + 1)) : ℤ) *
                (-1 : ℤ) ^ t
            else 0) =
          ∑ t ∈ Finset.range (min n m),
            (-1 : ℤ) ^ (n - (t + 1)) * (-1 : ℤ) ^ i * (compCount m i (n - (t + 1)) : ℤ) *
              (-1 : ℤ) ^ t := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range m).filter (fun t => t + 1 ≤ n) =
            Finset.range (min n m) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
          omega
        rw [hfilt]
      exact hmin2.symm
    rw [hrange]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with hle
    · have hsign : (-1 : ℤ) ^ (n - (t + 1)) * (-1 : ℤ) ^ i * (-1 : ℤ) ^ t =
          (-1 : ℤ) ^ n * (-1 : ℤ) ^ (i + 1) := by
        have h1 : n - (t + 1) + t + 1 = n := by omega
        calc (-1 : ℤ) ^ (n - (t + 1)) * (-1 : ℤ) ^ i * (-1 : ℤ) ^ t
            = (-1 : ℤ) ^ (n - (t + 1) + t) * (-1 : ℤ) ^ i := by
              rw [pow_add]; ring
          _ = (-1 : ℤ) ^ (n - (t + 1) + t) * (-1 : ℤ) * (-1 : ℤ) * (-1 : ℤ) ^ i := by ring
          _ = (-1 : ℤ) ^ (n - (t + 1) + t + 1) * (-1 : ℤ) ^ (i + 1) := by
              rw [pow_succ, pow_succ]; ring
          _ = (-1 : ℤ) ^ n * (-1 : ℤ) ^ (i + 1) := by rw [h1]
      calc (-1 : ℤ) ^ (n - (t + 1)) * (-1 : ℤ) ^ i * (compCount m i (n - (t + 1)) : ℤ) *
              (-1 : ℤ) ^ t
          = ((-1 : ℤ) ^ (n - (t + 1)) * (-1 : ℤ) ^ i * (-1 : ℤ) ^ t) *
              (compCount m i (n - (t + 1)) : ℤ) := by ring
        _ = (-1 : ℤ) ^ n * (-1 : ℤ) ^ (i + 1) * (compCount m i (n - (t + 1)) : ℤ) := by
              rw [hsign]
    · simp

private lemma coeff_U_ps_pow_eq_zero_of_lt {m n i : ℕ} (h : n < i) :
    PowerSeries.coeff n (U_ps m ^ i) = 0 := by
  rw [coeff_U_ps_pow, compCount_eq_zero_of_lt h]
  simp

private lemma onePlusX_mul_one_sub_U_ps {m : ℕ} (heven : Even m) :
    (1 + PowerSeries.X) * (1 - U_ps m) = 1 + PowerSeries.X ^ (m + 1) := by
  ext n
  have hsub : ∀ k : ℕ, PowerSeries.coeff k (1 - U_ps m) =
      if k ≤ m then (-1 : ℤ) ^ k else 0 := fun k => by
    rw [map_sub, PowerSeries.coeff_one]
    simp only [U_ps, PowerSeries.coeff_mk]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hkm : k ≤ m
      · have h1 : 1 ≤ k ∧ k ≤ m := ⟨Nat.pos_of_ne_zero hk0, hkm⟩
        simp only [hk0, h1.1, h1.2, and_self, ↓reduceIte, zero_sub]
        have hk : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk, pow_succ]
        ring
      · simp [hk0, hkm]
  rw [add_mul, one_mul, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, hsub 0]
    simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, hsub (n + 1), hsub n]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    by_cases hnm : n + 1 ≤ m
    · have hnm1 : n ≤ m := by omega
      have hne : n + 1 ≠ m + 1 := by omega
      simp only [hnm, hnm1, hne, ↓reduceIte]
      rw [pow_succ]
      ring
    · by_cases hneq : n + 1 = m + 1
      · have hnm' : n = m := by omega
        subst hnm'
        simp only [not_le.mpr (Nat.lt_succ_self n), le_refl, ↓reduceIte, zero_add]
        exact heven.neg_one_pow
      · have hnm1 : ¬ (n ≤ m) := by omega
        have hne_nm : n ≠ m := by omega
        simp [hnm, hnm1, hne_nm]

private noncomputable def geomBinom (U : PowerSeries ℤ) (j : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    ∑ i ∈ Finset.range (n + 1), (Nat.choose (i + j) j : ℤ) * PowerSeries.coeff n (U ^ i)

private lemma coeff_geomBinom_eq_partial (U : PowerSeries ℤ)
    (hU : ∀ n i : ℕ, n < i → PowerSeries.coeff n (U ^ i) = 0)
    (j n N : ℕ) (hN : n ≤ N) :
    PowerSeries.coeff n (geomBinom U j) =
      PowerSeries.coeff n (∑ i ∈ Finset.range (N + 1), (Nat.choose (i + j) j : ℤ) • U ^ i) := by
  simp only [geomBinom, PowerSeries.coeff_mk]
  rw [map_sum]
  have hterm : ∀ i : ℕ,
      PowerSeries.coeff n ((Nat.choose (i + j) j : ℤ) • U ^ i) =
        (Nat.choose (i + j) j : ℤ) * PowerSeries.coeff n (U ^ i) := fun i => by
    rw [map_zsmul (PowerSeries.coeff n), smul_eq_mul]
  simp_rw [hterm]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun i _ hi => ?_
  have hlt : n < i := by
    simp only [Finset.mem_range, not_lt] at hi
    omega
  rw [hU n i hlt, mul_zero]

private lemma coeff_mul_eq_of_coeff_eq {A B C : PowerSeries ℤ} {n : ℕ}
    (h : ∀ k ≤ n, PowerSeries.coeff k B = PowerSeries.coeff k C) :
    PowerSeries.coeff n (A * B) = PowerSeries.coeff n (A * C) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h (n - k) (Nat.sub_le n k)]

private lemma one_sub_mul_geomBinom_zero (U : PowerSeries ℤ)
    (hU : ∀ n i : ℕ, n < i → PowerSeries.coeff n (U ^ i) = 0) :
    (1 - U) * geomBinom U 0 = 1 := by
  ext n
  have hpart : ∀ k ≤ n, PowerSeries.coeff k (geomBinom U 0) =
      PowerSeries.coeff k (∑ i ∈ Finset.range (n + 1), U ^ i) := fun k hk => by
    simpa using coeff_geomBinom_eq_partial U hU 0 k n hk
  rw [coeff_mul_eq_of_coeff_eq hpart]
  have htel : (1 - U) * ∑ i ∈ Finset.range (n + 1), U ^ i = 1 - U ^ (n + 1) := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.range (n + 1), U * U ^ i =
        ∑ i ∈ Finset.range (n + 1), U ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ => by rw [pow_succ']
    rw [h1, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [pow_zero]
    ring
  rw [htel, map_sub, hU n (n + 1) (Nat.lt_succ_self n), sub_zero]

private lemma one_sub_mul_geomBinom_succ (U : PowerSeries ℤ)
    (hU : ∀ n i : ℕ, n < i → PowerSeries.coeff n (U ^ i) = 0) (j : ℕ) :
    (1 - U) * geomBinom U (j + 1) = geomBinom U j := by
  ext n
  have hpart : ∀ k ≤ n, PowerSeries.coeff k (geomBinom U (j + 1)) =
      PowerSeries.coeff k
        (∑ i ∈ Finset.range (n + 1), (Nat.choose (i + (j + 1)) (j + 1) : ℤ) • U ^ i) :=
    fun k hk => coeff_geomBinom_eq_partial U hU (j + 1) k n hk
  rw [coeff_mul_eq_of_coeff_eq hpart]
  rw [coeff_geomBinom_eq_partial U hU j n n le_rfl]
  have htel :
      (1 - U) * ∑ i ∈ Finset.range (n + 1), (Nat.choose (i + (j + 1)) (j + 1) : ℤ) • U ^ i =
      (∑ i ∈ Finset.range (n + 1), (Nat.choose (i + j) j : ℤ) • U ^ i) -
        (Nat.choose (n + (j + 1)) (j + 1) : ℤ) • U ^ (n + 1) := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hshift :
        ∑ i ∈ Finset.range (n + 1), U * ((Nat.choose (i + (j + 1)) (j + 1) : ℤ) • U ^ i) =
        ∑ i ∈ Finset.range (n + 1), (Nat.choose (i + (j + 1)) (j + 1) : ℤ) • U ^ (i + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, pow_succ']
    rw [hshift]
    rw [Finset.sum_range_succ' (fun i => (Nat.choose (i + (j + 1)) (j + 1) : ℤ) • U ^ i) n]
    rw [Finset.sum_range_succ (fun i => (Nat.choose (i + (j + 1)) (j + 1) : ℤ) • U ^ (i + 1)) n]
    rw [Finset.sum_range_succ' (fun i => (Nat.choose (i + j) j : ℤ) • U ^ i) n]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_smul, pow_zero]
    have hdiff :
        (∑ i ∈ Finset.range n, (Nat.choose (i + 1 + (j + 1)) (j + 1) : ℤ) • U ^ (i + 1)) -
        (∑ i ∈ Finset.range n, (Nat.choose (i + (j + 1)) (j + 1) : ℤ) • U ^ (i + 1)) =
        ∑ i ∈ Finset.range n, (Nat.choose (i + 1 + j) j : ℤ) • U ^ (i + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul]
      congr 1
      have hpas : Nat.choose (i + 1 + (j + 1)) (j + 1) =
          Nat.choose (i + 1 + j) j + Nat.choose (i + (j + 1)) (j + 1) := by
        have h1 : i + 1 + (j + 1) = (i + (j + 1)) + 1 := by omega
        have h2 : i + (j + 1) = i + 1 + j := by omega
        rw [h1, Nat.choose_succ_succ, ← h2]
      have hpasZ : (Nat.choose (i + 1 + (j + 1)) (j + 1) : ℤ) =
          (Nat.choose (i + 1 + j) j : ℤ) + (Nat.choose (i + (j + 1)) (j + 1) : ℤ) := by
        exact_mod_cast hpas
      linarith
    calc (∑ i ∈ Finset.range n, (Nat.choose (i + 1 + (j + 1)) (j + 1) : ℤ) • U ^ (i + 1)) + 1 -
          ((∑ i ∈ Finset.range n, (Nat.choose (i + (j + 1)) (j + 1) : ℤ) • U ^ (i + 1)) +
            (Nat.choose (n + (j + 1)) (j + 1) : ℤ) • U ^ (n + 1))
        = ((∑ i ∈ Finset.range n, (Nat.choose (i + 1 + (j + 1)) (j + 1) : ℤ) • U ^ (i + 1)) -
            (∑ i ∈ Finset.range n, (Nat.choose (i + (j + 1)) (j + 1) : ℤ) • U ^ (i + 1))) + 1 -
            (Nat.choose (n + (j + 1)) (j + 1) : ℤ) • U ^ (n + 1) := by abel
      _ = (∑ i ∈ Finset.range n, (Nat.choose (i + 1 + j) j : ℤ) • U ^ (i + 1)) + 1 -
            (Nat.choose (n + (j + 1)) (j + 1) : ℤ) • U ^ (n + 1) := by rw [hdiff]
  rw [htel, map_sub, map_zsmul (PowerSeries.coeff n), hU n (n + 1) (Nat.lt_succ_self n), smul_zero, sub_zero]

private lemma one_sub_pow_mul_geomBinom (U : PowerSeries ℤ)
    (hU : ∀ n i : ℕ, n < i → PowerSeries.coeff n (U ^ i) = 0) (j : ℕ) :
    (1 - U) ^ (j + 1) * geomBinom U j = 1 := by
  induction j with
  | zero =>
    simpa using one_sub_mul_geomBinom_zero U hU
  | succ j ih =>
    rw [pow_succ, mul_assoc, one_sub_mul_geomBinom_succ U hU j, ih]

private noncomputable def G_ps (p j : ℕ) : PowerSeries ℤ :=
  geomBinom (-(PowerSeries.X ^ p)) j

private lemma coeff_neg_X_pow_pow (p n i : ℕ) :
    PowerSeries.coeff n ((-(PowerSeries.X ^ p : PowerSeries ℤ)) ^ i) =
      if n = p * i then (-1 : ℤ) ^ i else 0 := by
  have h1 : (-(PowerSeries.X ^ p : PowerSeries ℤ)) ^ i =
      (-1 : ℤ) ^ i • (PowerSeries.X : PowerSeries ℤ) ^ (p * i) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, zsmul_eq_mul]
    simp
  rw [h1, map_zsmul (PowerSeries.coeff n), PowerSeries.coeff_X_pow, smul_eq_mul]
  split_ifs <;> simp

private lemma coeff_neg_X_pow_pow_eq_zero_of_lt {p n i : ℕ} (hp : 0 < p) (h : n < i) :
    PowerSeries.coeff n ((-(PowerSeries.X ^ p : PowerSeries ℤ)) ^ i) = 0 := by
  rw [coeff_neg_X_pow_pow]
  have hne : n ≠ p * i := by
    have : i ≤ p * i := Nat.le_mul_of_pos_left i hp
    omega
  simp [hne]

private lemma coeff_G_ps {p : ℕ} (hp : 0 < p) (j n : ℕ) :
    PowerSeries.coeff n (G_ps p j) =
      if p ∣ n then (-1 : ℤ) ^ (n / p) * (Nat.choose (n / p + j) j : ℤ) else 0 := by
  simp only [G_ps, geomBinom, PowerSeries.coeff_mk, coeff_neg_X_pow_pow]
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hqdiv : n / p = q := by rw [hq, Nat.mul_div_cancel_left q hp]
    rw [hqdiv]
    have hqmem : q ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      have : q ≤ p * q := Nat.le_mul_of_pos_left q hp
      omega
    rw [Finset.sum_eq_single q]
    · simp [hq, mul_comm]
    · intro i _ hi
      have hne : n ≠ p * i := by
        intro h
        rw [hq] at h
        exact hi (Nat.eq_of_mul_eq_mul_left hp h).symm
      simp [hne]
    · intro hnot
      exact absurd hqmem hnot
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : n ≠ p * i := fun h => hdvd ⟨i, h⟩
    simp [hne]

private lemma geomBinom_U_ps_eq_G_ps_mul {m : ℕ} (heven : Even m) (j : ℕ) :
    geomBinom (U_ps m) j = G_ps (m + 1) j * (1 + PowerSeries.X) ^ (j + 1) := by
  have hp : 0 < m + 1 := Nat.succ_pos m
  have h1 : (1 - U_ps m) ^ (j + 1) * geomBinom (U_ps m) j = 1 :=
    one_sub_pow_mul_geomBinom (U_ps m) (fun n i h => coeff_U_ps_pow_eq_zero_of_lt h) j
  have h2 : (1 + PowerSeries.X ^ (m + 1)) ^ (j + 1) * G_ps (m + 1) j = 1 := by
    have := one_sub_pow_mul_geomBinom (-(PowerSeries.X ^ (m + 1)))
      (fun n i h => coeff_neg_X_pow_pow_eq_zero_of_lt hp h) j
    simpa [G_ps, sub_neg_eq_add] using this
  have h3 : (1 + PowerSeries.X ^ (m + 1)) ^ (j + 1) * geomBinom (U_ps m) j =
      (1 + PowerSeries.X) ^ (j + 1) := by
    rw [← onePlusX_mul_one_sub_U_ps heven, mul_pow, mul_assoc, h1, mul_one]
  calc geomBinom (U_ps m) j
      = 1 * geomBinom (U_ps m) j := (one_mul _).symm
    _ = (G_ps (m + 1) j * (1 + PowerSeries.X ^ (m + 1)) ^ (j + 1)) * geomBinom (U_ps m) j := by
        rw [mul_comm (G_ps (m + 1) j), h2]
    _ = G_ps (m + 1) j * ((1 + PowerSeries.X ^ (m + 1)) ^ (j + 1) * geomBinom (U_ps m) j) := by
        rw [mul_assoc]
    _ = G_ps (m + 1) j * (1 + PowerSeries.X) ^ (j + 1) := by rw [h3]

private def aCoeff : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => -aCoeff k 0
  | k + 1, j + 1 => (j + 1 : ℤ) * aCoeff k j - (j + 2 : ℤ) * aCoeff k (j + 1)

private lemma aCoeff_eq_zero_of_lt : ∀ {k j : ℕ}, k < j → aCoeff k j = 0
  | 0, 0, h => absurd h (Nat.not_lt_zero 0)
  | 0, _ + 1, _ => rfl
  | k + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, j + 1, h => by
    simp only [aCoeff]
    rw [aCoeff_eq_zero_of_lt (by omega : k < j), aCoeff_eq_zero_of_lt (by omega : k < j + 1)]
    ring

private lemma aCoeff_diag : ∀ k : ℕ, aCoeff k k = (k.factorial : ℤ)
  | 0 => rfl
  | k + 1 => by
    rw [aCoeff, aCoeff_diag k, aCoeff_eq_zero_of_lt (Nat.lt_succ_self k), Nat.factorial_succ]
    push_cast
    ring

private lemma two_mul_aCoeff_sub_diag : ∀ k : ℕ,
    2 * aCoeff (k + 1) k = -(((k + 2).factorial : ℤ))
  | 0 => by decide
  | k + 1 => by
    have ih := two_mul_aCoeff_sub_diag k
    have hd := aCoeff_diag (k + 1)
    rw [aCoeff, hd]
    have hfac1 : ((k + 3).factorial : ℤ) = (k + 3 : ℤ) * ((k + 2).factorial : ℤ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((k + 2).factorial : ℤ) = (k + 2 : ℤ) * ((k + 1).factorial : ℤ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h3 : k + 1 + 2 = k + 3 := by omega
    rw [h3]
    linear_combination (k + 1 : ℤ) * ih + 2 * hfac2 + hfac1

private lemma pow_eq_sum_aCoeff (k i : ℕ) :
    (i : ℤ) ^ k = ∑ j ∈ Finset.range (k + 1), aCoeff k j * (Nat.choose (i + j) j : ℤ) := by
  induction k with
  | zero => simp [aCoeff]
  | succ k ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    have hstep : ∀ j : ℕ,
        aCoeff k j * (Nat.choose (i + j) j : ℤ) * (i : ℤ) =
        aCoeff k j * ((j + 1 : ℤ) * (Nat.choose (i + (j + 1)) (j + 1) : ℤ) -
          (j + 1 : ℤ) * (Nat.choose (i + j) j : ℤ)) := fun j => by
      have hch := Nat.add_one_mul_choose_eq (i + j) j
      have hchZ : ((i + j + 1 : ℕ) : ℤ) * (Nat.choose (i + j) j : ℤ) =
          (Nat.choose (i + j + 1) (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) := by
        exact_mod_cast hch
      have hadd : i + (j + 1) = i + j + 1 := by omega
      rw [hadd]
      push_cast at hchZ
      linear_combination aCoeff k j * hchZ
    simp_rw [hstep]
    have hsplit :
        ∑ j ∈ Finset.range (k + 1),
          aCoeff k j * ((j + 1 : ℤ) * (Nat.choose (i + (j + 1)) (j + 1) : ℤ) -
            (j + 1 : ℤ) * (Nat.choose (i + j) j : ℤ)) =
        (∑ j ∈ Finset.range (k + 1),
          (j + 1 : ℤ) * aCoeff k j * (Nat.choose (i + (j + 1)) (j + 1) : ℤ)) -
        (∑ j ∈ Finset.range (k + 1),
          (j + 1 : ℤ) * aCoeff k j * (Nat.choose (i + j) j : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    rw [Finset.sum_range_succ' (fun j => aCoeff (k + 1) j * (Nat.choose (i + j) j : ℤ)) (k + 1)]
    simp only [aCoeff, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [Finset.sum_range_succ' (fun j => (j + 1 : ℤ) * aCoeff k j * (Nat.choose (i + j) j : ℤ)) k]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [Finset.sum_range_succ (fun j => (j + 1 : ℤ) * aCoeff k j * (Nat.choose (i + (j + 1)) (j + 1) : ℤ)) k]
    have hlast :
        ∑ j ∈ Finset.range (k + 1),
          ((j + 1 : ℤ) * aCoeff k j - (j + 2 : ℤ) * aCoeff k (j + 1)) *
            (Nat.choose (i + (j + 1)) (j + 1) : ℤ) =
        (∑ j ∈ Finset.range k,
          ((j + 1 : ℤ) * aCoeff k j - (j + 2 : ℤ) * aCoeff k (j + 1)) *
            (Nat.choose (i + (j + 1)) (j + 1) : ℤ)) +
        (k + 1 : ℤ) * aCoeff k k * (Nat.choose (i + (k + 1)) (k + 1) : ℤ) := by
      rw [Finset.sum_range_succ, aCoeff_eq_zero_of_lt (Nat.lt_succ_self k)]
      ring
    rw [hlast]
    have hmid :
        ∑ j ∈ Finset.range k,
          ((j + 1 : ℤ) * aCoeff k j - (j + 2 : ℤ) * aCoeff k (j + 1)) *
            (Nat.choose (i + (j + 1)) (j + 1) : ℤ) =
        (∑ j ∈ Finset.range k,
          (j + 1 : ℤ) * aCoeff k j * (Nat.choose (i + (j + 1)) (j + 1) : ℤ)) -
        (∑ j ∈ Finset.range k,
          ((j + 1 : ℕ) + 1 : ℤ) * aCoeff k (j + 1) * (Nat.choose (i + (j + 1)) (j + 1) : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hmid]
    push_cast
    ring

private lemma weightedSum_eq_sum_G_ps {m : ℕ} (heven : Even m) (k n : ℕ) :
    (-1 : ℤ) ^ n * weightedSumFn m k n =
      ∑ j ∈ Finset.range (k + 1),
        aCoeff k j * PowerSeries.coeff n (G_ps (m + 1) j * (1 + PowerSeries.X) ^ (j + 1)) := by
  unfold weightedSumFn
  rw [Finset.mul_sum]
  have h1 :
      ∑ i ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ n * ((-1 : ℤ) ^ i * (i : ℤ) ^ k * (compCount m i n : ℤ)) =
      ∑ i ∈ Finset.range (n + 1),
        (i : ℤ) ^ k * PowerSeries.coeff n (U_ps m ^ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_U_ps_pow]
    ring
  rw [h1]
  simp_rw [pow_eq_sum_aCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← geomBinom_U_ps_eq_G_ps_mul heven j]
  simp only [geomBinom, PowerSeries.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private noncomputable def binomPoly (j b : ℕ) : Polynomial ℚ :=
  ((j.factorial : ℚ)⁻¹) •
    ∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C ((i + 1 : ℚ) - (b : ℚ)))

private lemma binomPoly_eval (j b q : ℕ) (hb : b ≤ q) :
    (binomPoly j b).eval (q : ℚ) = (Nat.choose (q - b + j) j : ℚ) := by
  induction j with
  | zero => simp [binomPoly]
  | succ j ih =>
    unfold binomPoly at ih ⊢
    rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod, Finset.prod_range_succ]
    rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod] at ih
    have hfac : ((j + 1).factorial : ℚ) = ((j + 1 : ℕ) : ℚ) * (j.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hch := Nat.add_one_mul_choose_eq (q - b + j) j
    have hchQ : (((q - b + j + 1 : ℕ) : ℚ)) * (Nat.choose (q - b + j) j : ℚ) =
        (Nat.choose (q - b + j + 1) (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
      exact_mod_cast hch
    have hsub : ((q : ℚ) + ((j + 1 : ℚ) - (b : ℚ))) = ((q - b + j + 1 : ℕ) : ℚ) := by
      have hqb : (q - b : ℕ) + b = q := Nat.sub_add_cancel hb
      have hqbQ : ((q - b : ℕ) : ℚ) + (b : ℚ) = (q : ℚ) := by exact_mod_cast hqb
      push_cast
      linarith
    have hadd : q - b + (j + 1) = q - b + j + 1 := by omega
    rw [hadd, hfac, mul_inv]
    have hlast : Polynomial.eval (q : ℚ) (Polynomial.X + Polynomial.C ((j + 1 : ℚ) - (b : ℚ))) =
        ((q - b + j + 1 : ℕ) : ℚ) := by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact hsub
    rw [hlast]
    have hrearr :
        ((j + 1 : ℕ) : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ *
          ((∏ x ∈ Finset.range j, Polynomial.eval (q : ℚ) (Polynomial.X + Polynomial.C ((x + 1 : ℚ) - (b : ℚ)))) *
            ((q - b + j + 1 : ℕ) : ℚ)) =
        ((j + 1 : ℕ) : ℚ)⁻¹ *
          (((q - b + j + 1 : ℕ) : ℚ) *
            ((j.factorial : ℚ)⁻¹ *
              ∏ x ∈ Finset.range j, Polynomial.eval (q : ℚ) (Polynomial.X + Polynomial.C ((x + 1 : ℚ) - (b : ℚ))))) := by
      ring
    rw [hrearr, ih, hchQ]
    have hjne : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    field_simp [hjne]

private lemma prod_X_add_C_props (j : ℕ) (f : ℕ → ℚ) :
    (∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C (f i))).natDegree ≤ j ∧
    (∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C (f i))).coeff j = 1 ∧
    (1 ≤ j → (∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C (f i))).coeff (j - 1) =
      ∑ i ∈ Finset.range j, f i) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    rcases ih with ⟨hdeg, htop, hsub⟩
    rw [Finset.prod_range_succ]
    set P := ∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C (f i))
    have hX : (Polynomial.X + Polynomial.C (f j)).natDegree ≤ 1 := by
      exact le_trans (Polynomial.natDegree_add_le _ _) (by simp)
    have hdeg' : (P * (Polynomial.X + Polynomial.C (f j))).natDegree ≤ j + 1 :=
      le_trans (Polynomial.natDegree_mul_le) (Nat.add_le_add hdeg hX)
    have hcoeff_succ : ∀ n : ℕ,
        (P * (Polynomial.X + Polynomial.C (f j))).coeff (n + 1) =
          P.coeff n + f j * P.coeff (n + 1) := fun n => by
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, mul_comm]
    have hPzero : P.coeff (j + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg)
    refine ⟨hdeg', ?_, ?_⟩
    · rw [hcoeff_succ j, htop, hPzero]
      ring
    · intro _
      rw [Nat.add_sub_cancel, Finset.sum_range_succ]
      cases j with
      | zero =>
        simp [P]
      | succ j' =>
        have hsub' := hsub (Nat.succ_pos j')
        rw [Nat.add_sub_cancel] at hsub'
        rw [hcoeff_succ j', hsub', htop, mul_one]

private lemma binomPoly_natDegree_le (j b : ℕ) : (binomPoly j b).natDegree ≤ j := by
  unfold binomPoly
  exact le_trans (Polynomial.natDegree_smul_le _ _) (prod_X_add_C_props j _).1

private lemma binomPoly_coeff_top (j b : ℕ) :
    (binomPoly j b).coeff j = (j.factorial : ℚ)⁻¹ := by
  unfold binomPoly
  rw [Polynomial.coeff_smul, smul_eq_mul, (prod_X_add_C_props j _).2.1, mul_one]

private lemma sum_range_add_one_rat (j : ℕ) :
    ∑ i ∈ Finset.range j, ((i : ℚ) + 1) = ((j : ℚ) * ((j : ℚ) + 1)) / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma binomPoly_coeff_sub_one (j b : ℕ) (hj : 1 ≤ j) :
    (binomPoly j b).coeff (j - 1) =
      (j.factorial : ℚ)⁻¹ * (((j : ℚ) * ((j : ℚ) + 1)) / 2 - (j : ℚ) * (b : ℚ)) := by
  unfold binomPoly
  rw [Polynomial.coeff_smul, smul_eq_mul, (prod_X_add_C_props j _).2.2 hj]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_range_add_one_rat j]

private def C_val (p k r : ℕ) : ℤ :=
  ∑ s ∈ (Finset.range (k + 2)).filter (fun s => s % p = r),
    (-1 : ℤ) ^ (s / p) * (Nat.choose (k + 1) s : ℤ)

private noncomputable def Q_poly (p k r : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (k + 1),
    (aCoeff k j : ℚ) •
      ∑ s ∈ (Finset.range (j + 2)).filter (fun s => s % p = r),
        ((-1 : ℚ) ^ (s / p) * (Nat.choose (j + 1) s : ℚ)) • binomPoly j (s / p)

private lemma coeff_one_add_X_pow (d s : ℕ) :
    PowerSeries.coeff s ((1 + PowerSeries.X : PowerSeries ℤ) ^ d) =
      (Nat.choose d s : ℤ) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, map_sum]
  have hterm : ∀ i : ℕ,
      PowerSeries.coeff s ((PowerSeries.X : PowerSeries ℤ) ^ i * (Nat.choose d i : PowerSeries ℤ)) =
        if s = i then (Nat.choose d i : ℤ) else 0 := fun i => by
    rw [mul_comm, ← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul_X_pow]
  simp_rw [hterm]
  by_cases hsd : s ≤ d
  · rw [Finset.sum_eq_single s]
    · simp
    · intro i _ hi
      have : s ≠ i := fun h => hi h.symm
      simp [this]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hsd)) hnot
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hsd), Nat.cast_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    have : s ≠ i := by
      have := Finset.mem_range.mp hi
      omega
    simp [this]

private lemma weightedSum_eq_Q_poly_eval {m : ℕ} (hm : 0 < m) (heven : Even m)
    (k q r : ℕ) (hr : r < m + 1) (hq : k + 1 ≤ q) :
    (((-1 : ℤ) ^ (q * (m + 1) + r) * weightedSumFn m k (q * (m + 1) + r) : ℤ) : ℚ) =
      (-1 : ℚ) ^ q * (Q_poly (m + 1) k r).eval (q : ℚ) := by
  set p := m + 1
  have hp : 2 ≤ p := by omega
  have hppos : 0 < p := by omega
  rw [weightedSum_eq_sum_G_ps heven k (q * p + r)]
  unfold Q_poly
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_finsetSum]
  rw [mul_left_comm ((-1 : ℚ) ^ q)]
  congr 1
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hswap :
      ∑ a ∈ Finset.range (q * p + r + 1),
        PowerSeries.coeff a (G_ps p j) *
          PowerSeries.coeff (q * p + r - a) ((1 + PowerSeries.X : PowerSeries ℤ) ^ (j + 1)) =
      ∑ s ∈ Finset.range (q * p + r + 1),
        PowerSeries.coeff (q * p + r - s) (G_ps p j) *
          PowerSeries.coeff s ((1 + PowerSeries.X : PowerSeries ℤ) ^ (j + 1)) := by
    have href := Finset.sum_range_reflect (fun s =>
      PowerSeries.coeff (q * p + r - s) (G_ps p j) *
        PowerSeries.coeff s ((1 + PowerSeries.X : PowerSeries ℤ) ^ (j + 1))) (q * p + r + 1)
    rw [← href]
    refine Finset.sum_congr rfl fun a ha => ?_
    have han : a ≤ q * p + r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hsub1 : q * p + r + 1 - 1 - a = q * p + r - a := by omega
    have hsub2 : q * p + r - (q * p + r - a) = a := Nat.sub_sub_self han
    rw [hsub1, hsub2]
  rw [hswap]
  simp_rw [coeff_one_add_X_pow]
  have hle_n : j + 1 ≤ q * p + r := by
    have : k + 1 ≤ q * p := le_trans hq (Nat.le_mul_of_pos_right q hppos)
    omega
  have htrunc :
      ∑ s ∈ Finset.range (q * p + r + 1),
        PowerSeries.coeff (q * p + r - s) (G_ps p j) * (Nat.choose (j + 1) s : ℤ) =
      ∑ s ∈ Finset.range (j + 2),
        PowerSeries.coeff (q * p + r - s) (G_ps p j) * (Nat.choose (j + 1) s : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle_n)) fun s _ hs => ?_
    have hgt : j + 1 < s := by
      simp only [Finset.mem_range, not_lt] at hs
      omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
  rw [htrunc]
  simp_rw [coeff_G_ps hppos]
  have hfilt :
      ∑ s ∈ Finset.range (j + 2),
        (if p ∣ q * p + r - s then
          (-1 : ℤ) ^ ((q * p + r - s) / p) * (Nat.choose ((q * p + r - s) / p + j) j : ℤ)
        else 0) * (Nat.choose (j + 1) s : ℤ) =
      ∑ s ∈ (Finset.range (j + 2)).filter (fun s => s % p = r),
        (-1 : ℤ) ^ (q - s / p) * (Nat.choose (q - s / p + j) j : ℤ) *
          (Nat.choose (j + 1) s : ℤ) := by
    have h1 :
        ∑ s ∈ Finset.range (j + 2),
          (if p ∣ q * p + r - s then
            (-1 : ℤ) ^ ((q * p + r - s) / p) * (Nat.choose ((q * p + r - s) / p + j) j : ℤ)
          else 0) * (Nat.choose (j + 1) s : ℤ) =
        ∑ s ∈ Finset.range (j + 2),
          if s % p = r then
            (-1 : ℤ) ^ (q - s / p) * (Nat.choose (q - s / p + j) j : ℤ) *
              (Nat.choose (j + 1) s : ℤ)
          else 0 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsle : s ≤ q * p + r := by
        have := Finset.mem_range.mp hs
        omega
      have hble : s / p ≤ q := by
        have : s ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have : s / p ≤ s := Nat.div_le_self s p
        omega
      have hdiv_iff : p ∣ q * p + r - s ↔ s % p = r := by
        constructor
        · rintro ⟨t, ht⟩
          have hsum : s + p * t = q * p + r := by omega
          have hmod := congrArg (· % p) hsum
          simp only [Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_right] at hmod
          rw [Nat.mod_eq_of_lt hr] at hmod
          exact hmod
        · intro hmod
          have hdiv_eq : s = p * (s / p) + r := by
            have := Nat.div_add_mod s p
            omega
          refine ⟨q - s / p, ?_⟩
          have hmul : (q - s / p) * p = q * p - (s / p) * p := Nat.sub_mul q (s / p) p
          have hle_mul : (s / p) * p ≤ q * p := Nat.mul_le_mul_right p hble
          have hcomm : p * (q - s / p) = (q - s / p) * p := mul_comm _ _
          have hcomm2 : p * (s / p) = (s / p) * p := mul_comm _ _
          omega
      by_cases hmod : s % p = r
      · have hdvd : p ∣ q * p + r - s := hdiv_iff.mpr hmod
        have hdiv_eq : s = p * (s / p) + r := by
          have := Nat.div_add_mod s p
          omega
        have hquot : (q * p + r - s) / p = q - s / p := by
          have hsub : q * p + r - s = p * (q - s / p) := by
            have hmul : (q - s / p) * p = q * p - (s / p) * p := Nat.sub_mul q (s / p) p
            have hle_mul : (s / p) * p ≤ q * p := Nat.mul_le_mul_right p hble
            have hcomm : p * (q - s / p) = (q - s / p) * p := mul_comm _ _
            have hcomm2 : p * (s / p) = (s / p) * p := mul_comm _ _
            omega
          rw [hsub, Nat.mul_div_cancel_left _ hppos]
        simp only [hdvd, hmod, ↓reduceIte, hquot]
      · have hndvd : ¬ (p ∣ q * p + r - s) := fun h => hmod (hdiv_iff.mp h)
        simp [hndvd, hmod]
    rw [h1, ← Finset.sum_filter]
  rw [hfilt]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsle : s ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
  have hble : s / p ≤ q := by
    have : s / p ≤ s := Nat.div_le_self s p
    omega
  rw [Polynomial.eval_smul, smul_eq_mul, binomPoly_eval j (s / p) q hble]
  have hsign : (-1 : ℚ) ^ (q - s / p) = (-1 : ℚ) ^ q * (-1 : ℚ) ^ (s / p) := by
    have hqeq : q = (q - s / p) + s / p := (Nat.sub_add_cancel hble).symm
    conv_rhs => rw [hqeq, pow_add]
    have hsq : (-1 : ℚ) ^ (s / p) * (-1 : ℚ) ^ (s / p) = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℚ) ^ (q - s / p)
        = (-1 : ℚ) ^ (q - s / p) * ((-1 : ℚ) ^ (s / p) * (-1 : ℚ) ^ (s / p)) := by
          rw [hsq, mul_one]
      _ = (-1 : ℚ) ^ (q - s / p) * (-1 : ℚ) ^ (s / p) * (-1 : ℚ) ^ (s / p) := by ring
  rw [hsign]
  ring

private lemma Q_poly_natDegree_le (p k r : ℕ) : (Q_poly p k r).natDegree ≤ k := by
  unfold Q_poly
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le k, fun j hj => ?_⟩
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le k, fun s _ => ?_⟩
  exact le_trans (Polynomial.natDegree_smul_le _ _) (le_trans (binomPoly_natDegree_le j (s / p)) hjk)

private lemma Q_poly_coeff_k (p k r : ℕ) :
    (Q_poly p k r).coeff k = (C_val p k r : ℚ) := by
  unfold Q_poly C_val
  rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ]
  have hlt :
      ∑ j ∈ Finset.range k,
        ((aCoeff k j : ℚ) •
          ∑ s ∈ (Finset.range (j + 2)).filter (fun s => s % p = r),
            ((-1 : ℚ) ^ (s / p) * (Nat.choose (j + 1) s : ℚ)) • binomPoly j (s / p)).coeff k = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [Polynomial.coeff_smul, Polynomial.finsetSum_coeff, smul_eq_mul]
    have hinner :
        ∑ s ∈ (Finset.range (j + 2)).filter (fun s => s % p = r),
          (((-1 : ℚ) ^ (s / p) * (Nat.choose (j + 1) s : ℚ)) • binomPoly j (s / p)).coeff k = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [Polynomial.coeff_smul, smul_eq_mul]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (binomPoly_natDegree_le j _) hjk),
        mul_zero]
    rw [hinner, mul_zero]
  rw [hlt, zero_add, Polynomial.coeff_smul, smul_eq_mul, Polynomial.finsetSum_coeff]
  rw [aCoeff_diag k]
  simp_rw [Polynomial.coeff_smul, smul_eq_mul, binomPoly_coeff_top]
  rw [← Finset.sum_mul]
  have hfac : ((k.factorial : ℤ) : ℚ) * (k.factorial : ℚ)⁻¹ = 1 := by
    push_cast
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  calc ((k.factorial : ℤ) : ℚ) *
        ((∑ s ∈ (Finset.range (k + 2)).filter (fun s => s % p = r),
            (-1 : ℚ) ^ (s / p) * (Nat.choose (k + 1) s : ℚ)) * (k.factorial : ℚ)⁻¹)
      = (((k.factorial : ℤ) : ℚ) * (k.factorial : ℚ)⁻¹) *
        (∑ s ∈ (Finset.range (k + 2)).filter (fun s => s % p = r),
            (-1 : ℚ) ^ (s / p) * (Nat.choose (k + 1) s : ℚ)) := by ring
    _ = ∑ s ∈ (Finset.range (k + 2)).filter (fun s => s % p = r),
            (-1 : ℚ) ^ (s / p) * (Nat.choose (k + 1) s : ℚ) := by rw [hfac, one_mul]
    _ = ((∑ s ∈ (Finset.range (k + 2)).filter (fun s => s % p = r),
            (-1 : ℤ) ^ (s / p) * (Nat.choose (k + 1) s : ℤ) : ℤ) : ℚ) := by push_cast; rfl

private lemma C_val_recurrence {p : ℕ} (hp : 0 < p) (k r : ℕ) (hr : r < p) :
    C_val p (k + 1) r =
      C_val p k r + (if 0 < r then C_val p k (r - 1) else -C_val p k (p - 1)) := by
  unfold C_val
  have hsplit :
      ∑ s ∈ (Finset.range (k + 3)).filter (fun s => s % p = r),
        (-1 : ℤ) ^ (s / p) * (Nat.choose (k + 2) s : ℤ) =
      (∑ s ∈ (Finset.range (k + 2)).filter (fun s => s % p = r),
        (-1 : ℤ) ^ (s / p) * (Nat.choose (k + 1) s : ℤ)) +
      (∑ t ∈ (Finset.range (k + 2)).filter (fun t => (t + 1) % p = r),
        (-1 : ℤ) ^ ((t + 1) / p) * (Nat.choose (k + 1) t : ℤ)) := by
    rw [Finset.sum_filter, Finset.sum_range_succ']
    have h0 : (if 0 % p = r then (-1 : ℤ) ^ (0 / p) * (Nat.choose (k + 2) 0 : ℤ) else 0) =
        (if 0 % p = r then (-1 : ℤ) ^ (0 / p) * (Nat.choose (k + 1) 0 : ℤ) else 0) := by
      simp
    rw [h0]
    have hpas :
        ∑ t ∈ Finset.range (k + 2),
          (if (t + 1) % p = r then (-1 : ℤ) ^ ((t + 1) / p) * (Nat.choose (k + 2) (t + 1) : ℤ)
            else 0) =
        (∑ t ∈ Finset.range (k + 2),
          (if (t + 1) % p = r then (-1 : ℤ) ^ ((t + 1) / p) * (Nat.choose (k + 1) (t + 1) : ℤ)
            else 0)) +
        (∑ t ∈ Finset.range (k + 2),
          (if (t + 1) % p = r then (-1 : ℤ) ^ ((t + 1) / p) * (Nat.choose (k + 1) t : ℤ)
            else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs
      · rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      · simp
    rw [hpas]
    have hfirst :
        (∑ t ∈ Finset.range (k + 2),
          if (t + 1) % p = r then (-1 : ℤ) ^ ((t + 1) / p) * (Nat.choose (k + 1) (t + 1) : ℤ)
          else 0) +
        (if 0 % p = r then (-1 : ℤ) ^ (0 / p) * (Nat.choose (k + 1) 0 : ℤ) else 0) =
        ∑ s ∈ (Finset.range (k + 2)).filter (fun s => s % p = r),
          (-1 : ℤ) ^ (s / p) * (Nat.choose (k + 1) s : ℤ) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (k + 1))]
      simp only [Nat.cast_zero, mul_zero, ite_self, add_zero]
      rw [← Finset.sum_range_succ' (fun s =>
        if s % p = r then (-1 : ℤ) ^ (s / p) * (Nat.choose (k + 1) s : ℤ) else 0) (k + 1)]
      rw [Finset.sum_filter]
    have hsecond :
        ∑ t ∈ Finset.range (k + 2),
          (if (t + 1) % p = r then (-1 : ℤ) ^ ((t + 1) / p) * (Nat.choose (k + 1) t : ℤ) else 0) =
        ∑ t ∈ (Finset.range (k + 2)).filter (fun t => (t + 1) % p = r),
          (-1 : ℤ) ^ ((t + 1) / p) * (Nat.choose (k + 1) t : ℤ) :=
      (Finset.sum_filter _ _).symm
    linarith
  rw [hsplit]
  congr 1
  split_ifs with hr0
  · have hfilt : (Finset.range (k + 2)).filter (fun t => (t + 1) % p = r) =
        (Finset.range (k + 2)).filter (fun t => t % p = r - 1) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
      intro _
      have htmod : t % p < p := Nat.mod_lt t hp
      constructor
      · intro h
        rw [add_one_mod_eq] at h
        by_cases htop : t % p + 1 = p
        · rw [htop, Nat.mod_self] at h; omega
        · have hlt : t % p + 1 < p := by omega
          rw [Nat.mod_eq_of_lt hlt] at h; omega
      · intro h
        rw [add_one_mod_eq, h, Nat.sub_add_cancel hr0, Nat.mod_eq_of_lt hr]
    rw [hfilt]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hmod : t % p = r - 1 := (Finset.mem_filter.mp ht).2
    have hdiv : (t + 1) / p = t / p := by
      have h1 : t = p * (t / p) + (r - 1) := by have := Nat.div_add_mod t p; omega
      have h2 : t + 1 = r + p * (t / p) := by omega
      rw [h2, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add]
    rw [hdiv]
  · have hrzero : r = 0 := by omega
    subst hrzero
    have hfilt : (Finset.range (k + 2)).filter (fun t => (t + 1) % p = 0) =
        (Finset.range (k + 2)).filter (fun t => t % p = p - 1) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
      intro _
      have htmod : t % p < p := Nat.mod_lt t hp
      constructor
      · intro h
        rw [add_one_mod_eq] at h
        by_cases htop : t % p + 1 = p
        · omega
        · have hlt : t % p + 1 < p := by omega
          rw [Nat.mod_eq_of_lt hlt] at h; omega
      · intro h
        rw [add_one_mod_eq, h, Nat.sub_add_cancel hp, Nat.mod_self]
    rw [hfilt, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hmod : t % p = p - 1 := (Finset.mem_filter.mp ht).2
    have hdiv : (t + 1) / p = t / p + 1 := by
      have h1 : t = p * (t / p) + (p - 1) := by have := Nat.div_add_mod t p; omega
      have h2 : t + 1 = p * (t / p + 1) := by rw [mul_add, mul_one]; omega
      rw [h2, Nat.mul_div_cancel_left _ hp]
    rw [hdiv, pow_succ]
    ring

private lemma sum_s_mul_choose_eq {p : ℕ} (hp : 0 < p) (k r : ℕ) (hr : r < p) :
    ∑ s ∈ (Finset.range (k + 3)).filter (fun s => s % p = r),
      (-1 : ℤ) ^ (s / p) * (s : ℤ) * (Nat.choose (k + 2) s : ℤ) =
    (k + 2 : ℤ) * (if 0 < r then C_val p k (r - 1) else -C_val p k (p - 1)) := by
  rw [Finset.sum_filter, Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, ite_self, add_zero]
  have h1 :
      ∑ t ∈ Finset.range (k + 2),
        (if (t + 1) % p = r then
          (-1 : ℤ) ^ ((t + 1) / p) * ((t + 1 : ℕ) : ℤ) * (Nat.choose (k + 2) (t + 1) : ℤ)
        else 0) =
      (k + 2 : ℤ) * ∑ t ∈ (Finset.range (k + 2)).filter (fun t => (t + 1) % p = r),
        (-1 : ℤ) ^ ((t + 1) / p) * (Nat.choose (k + 1) t : ℤ) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · have hch := Nat.add_one_mul_choose_eq (k + 1) t
      have hchZ : ((k + 2 : ℕ) : ℤ) * (Nat.choose (k + 1) t : ℤ) =
          (Nat.choose (k + 2) (t + 1) : ℤ) * ((t + 1 : ℕ) : ℤ) := by
        exact_mod_cast hch
      push_cast at hchZ ⊢
      calc (-1 : ℤ) ^ ((t + 1) / p) * ((t : ℤ) + 1) * (Nat.choose (k + 2) (t + 1) : ℤ)
          = (-1 : ℤ) ^ ((t + 1) / p) * ((Nat.choose (k + 2) (t + 1) : ℤ) * ((t : ℤ) + 1)) := by ring
        _ = (-1 : ℤ) ^ ((t + 1) / p) * (((k : ℤ) + 2) * (Nat.choose (k + 1) t : ℤ)) := by rw [← hchZ]
        _ = ((k : ℤ) + 2) * ((-1 : ℤ) ^ ((t + 1) / p) * (Nat.choose (k + 1) t : ℤ)) := by ring
    · simp
  rw [h1]
  congr 1
  split_ifs with hr0
  · have hfilt : (Finset.range (k + 2)).filter (fun t => (t + 1) % p = r) =
        (Finset.range (k + 2)).filter (fun t => t % p = r - 1) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
      intro _
      have htmod : t % p < p := Nat.mod_lt t hp
      constructor
      · intro h
        rw [add_one_mod_eq] at h
        by_cases htop : t % p + 1 = p
        · rw [htop, Nat.mod_self] at h; omega
        · have hlt : t % p + 1 < p := by omega
          rw [Nat.mod_eq_of_lt hlt] at h; omega
      · intro h
        rw [add_one_mod_eq, h, Nat.sub_add_cancel hr0, Nat.mod_eq_of_lt hr]
    rw [hfilt]
    unfold C_val
    refine Finset.sum_congr rfl fun t ht => ?_
    have hmod : t % p = r - 1 := (Finset.mem_filter.mp ht).2
    have hdiv : (t + 1) / p = t / p := by
      have h1 : t = p * (t / p) + (r - 1) := by have := Nat.div_add_mod t p; omega
      have h2 : t + 1 = r + p * (t / p) := by omega
      rw [h2, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add]
    rw [hdiv]
  · have hrzero : r = 0 := by omega
    subst hrzero
    have hfilt : (Finset.range (k + 2)).filter (fun t => (t + 1) % p = 0) =
        (Finset.range (k + 2)).filter (fun t => t % p = p - 1) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
      intro _
      have htmod : t % p < p := Nat.mod_lt t hp
      constructor
      · intro h
        rw [add_one_mod_eq] at h
        by_cases htop : t % p + 1 = p
        · omega
        · have hlt : t % p + 1 < p := by omega
          rw [Nat.mod_eq_of_lt hlt] at h; omega
      · intro h
        rw [add_one_mod_eq, h, Nat.sub_add_cancel hp, Nat.mod_self]
    rw [hfilt]
    unfold C_val
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hmod : t % p = p - 1 := (Finset.mem_filter.mp ht).2
    have hdiv : (t + 1) / p = t / p + 1 := by
      have h1 : t = p * (t / p) + (p - 1) := by have := Nat.div_add_mod t p; omega
      have h2 : t + 1 = p * (t / p + 1) := by rw [mul_add, mul_one]; omega
      rw [h2, Nat.mul_div_cancel_left _ hp]
    rw [hdiv, pow_succ]
    ring

private lemma Q_poly_coeff_k_sub_one_of_C_zero {p : ℕ} (hp : 0 < p) (k r : ℕ) (hr : r < p)
    (hC : C_val p (k + 1) r = 0) :
    (Q_poly p (k + 1) r).coeff k =
      -(((k + 1 : ℚ) * ((k + 2 : ℚ)) * ((p : ℚ) - 2)) / (2 * (p : ℚ))) *
        (C_val p k r : ℚ) := by
  unfold Q_poly
  rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ, Finset.sum_range_succ]
  have hlt :
      ∑ j ∈ Finset.range k,
        ((aCoeff (k + 1) j : ℚ) •
          ∑ s ∈ (Finset.range (j + 2)).filter (fun s => s % p = r),
            ((-1 : ℚ) ^ (s / p) * (Nat.choose (j + 1) s : ℚ)) • binomPoly j (s / p)).coeff k = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [Polynomial.coeff_smul, Polynomial.finsetSum_coeff, smul_eq_mul]
    have hinner :
        ∑ s ∈ (Finset.range (j + 2)).filter (fun s => s % p = r),
          (((-1 : ℚ) ^ (s / p) * (Nat.choose (j + 1) s : ℚ)) • binomPoly j (s / p)).coeff k = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [Polynomial.coeff_smul, smul_eq_mul]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (binomPoly_natDegree_le j _) hjk),
        mul_zero]
    rw [hinner, mul_zero]
  rw [hlt, zero_add]
  have hterm_k :
      ((aCoeff (k + 1) k : ℚ) •
        ∑ s ∈ (Finset.range (k + 2)).filter (fun s => s % p = r),
          ((-1 : ℚ) ^ (s / p) * (Nat.choose (k + 1) s : ℚ)) • binomPoly k (s / p)).coeff k =
      -(((k + 1 : ℚ) * (k + 2 : ℚ)) / 2) * (C_val p k r : ℚ) := by
    rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_smul, smul_eq_mul, binomPoly_coeff_top]
    rw [← Finset.sum_mul]
    have ha : (aCoeff (k + 1) k : ℚ) * (k.factorial : ℚ)⁻¹ =
        -(((k + 1 : ℚ) * (k + 2 : ℚ)) / 2) := by
      have h2 := two_mul_aCoeff_sub_diag k
      have h2Q : (2 : ℚ) * (aCoeff (k + 1) k : ℚ) = -(((k + 2).factorial : ℚ)) := by
        exact_mod_cast h2
      have hfac : ((k + 2).factorial : ℚ) = (k + 2 : ℚ) * ((k + 1 : ℚ) * (k.factorial : ℚ)) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [hfac] at h2Q
      field_simp [hne]
      linarith
    have hCcast :
        (∑ s ∈ (Finset.range (k + 2)).filter (fun s => s % p = r),
            (-1 : ℚ) ^ (s / p) * (Nat.choose (k + 1) s : ℚ)) = (C_val p k r : ℚ) := by
      unfold C_val; push_cast; rfl
    calc (aCoeff (k + 1) k : ℚ) *
          ((∑ s ∈ (Finset.range (k + 2)).filter (fun s => s % p = r),
              (-1 : ℚ) ^ (s / p) * (Nat.choose (k + 1) s : ℚ)) * (k.factorial : ℚ)⁻¹)
        = ((aCoeff (k + 1) k : ℚ) * (k.factorial : ℚ)⁻¹) *
          (∑ s ∈ (Finset.range (k + 2)).filter (fun s => s % p = r),
              (-1 : ℚ) ^ (s / p) * (Nat.choose (k + 1) s : ℚ)) := by ring
      _ = -(((k + 1 : ℚ) * (k + 2 : ℚ)) / 2) * (C_val p k r : ℚ) := by rw [ha, hCcast]
  have hterm_k1 :
      ((aCoeff (k + 1) (k + 1) : ℚ) •
        ∑ s ∈ (Finset.range (k + 3)).filter (fun s => s % p = r),
          ((-1 : ℚ) ^ (s / p) * (Nat.choose (k + 2) s : ℚ)) • binomPoly (k + 1) (s / p)).coeff k =
      ((k + 1 : ℚ) * (k + 2 : ℚ) / (p : ℚ)) * (C_val p k r : ℚ) := by
    rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.finsetSum_coeff, aCoeff_diag (k + 1)]
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hcoeff_s : ∀ s ∈ (Finset.range (k + 3)).filter (fun s => s % p = r),
        (((-1 : ℚ) ^ (s / p) * (Nat.choose (k + 2) s : ℚ)) • binomPoly (k + 1) (s / p)).coeff k =
        (((k + 1).factorial : ℚ)⁻¹) *
          (((-1 : ℚ) ^ (s / p) * (Nat.choose (k + 2) s : ℚ)) *
            ((((k + 1 : ℚ) * ((k + 1 : ℚ) + 1)) / 2) - (k + 1 : ℚ) * ((s / p : ℕ) : ℚ))) := by
      intro s _
      rw [Polynomial.coeff_smul, smul_eq_mul]
      have hsub := binomPoly_coeff_sub_one (k + 1) (s / p) hk1
      rw [Nat.add_sub_cancel] at hsub
      rw [hsub]
      push_cast
      ring
    rw [Finset.sum_congr rfl hcoeff_s, ← Finset.mul_sum, ← mul_assoc]
    have hfac : (((k + 1).factorial : ℤ) : ℚ) * (((k + 1).factorial : ℚ)⁻¹) = 1 := by
      push_cast
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1)))
    rw [hfac, one_mul]
    have hsplit :
        ∑ s ∈ (Finset.range (k + 3)).filter (fun s => s % p = r),
          ((-1 : ℚ) ^ (s / p) * (Nat.choose (k + 2) s : ℚ)) *
            (((k + 1 : ℚ) * ((k + 1 : ℚ) + 1)) / 2 - (k + 1 : ℚ) * ((s / p : ℕ) : ℚ)) =
        (((k + 1 : ℚ) * ((k + 1 : ℚ) + 1)) / 2) * (C_val p (k + 1) r : ℚ) -
        (k + 1 : ℚ) * ∑ s ∈ (Finset.range (k + 3)).filter (fun s => s % p = r),
          (-1 : ℚ) ^ (s / p) * ((s / p : ℕ) : ℚ) * (Nat.choose (k + 2) s : ℚ) := by
      unfold C_val
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, hC, Int.cast_zero, mul_zero, zero_sub]
    have hsum_b :
        (p : ℚ) * ∑ s ∈ (Finset.range (k + 3)).filter (fun s => s % p = r),
          (-1 : ℚ) ^ (s / p) * ((s / p : ℕ) : ℚ) * (Nat.choose (k + 2) s : ℚ) =
        -((k + 2 : ℚ) * (C_val p k r : ℚ)) := by
      have hp_eq :
          (p : ℚ) * ∑ s ∈ (Finset.range (k + 3)).filter (fun s => s % p = r),
            (-1 : ℚ) ^ (s / p) * ((s / p : ℕ) : ℚ) * (Nat.choose (k + 2) s : ℚ) =
          (∑ s ∈ (Finset.range (k + 3)).filter (fun s => s % p = r),
            (-1 : ℚ) ^ (s / p) * (s : ℚ) * (Nat.choose (k + 2) s : ℚ)) -
          (r : ℚ) * (C_val p (k + 1) r : ℚ) := by
        unfold C_val
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hmod : s % p = r := (Finset.mem_filter.mp hs).2
        have hdiv : p * (s / p) + r = s := by have := Nat.div_add_mod s p; omega
        have hdivQ : (p : ℚ) * ((s / p : ℕ) : ℚ) + (r : ℚ) = (s : ℚ) := by exact_mod_cast hdiv
        linear_combination (-1 : ℚ) ^ (s / p) * (Nat.choose (k + 2) s : ℚ) * hdivQ
      rw [hp_eq, hC, Int.cast_zero, mul_zero, sub_zero]
      have hrec := C_val_recurrence hp k r hr
      rw [hC] at hrec
      have hsum_s := sum_s_mul_choose_eq hp k r hr
      have hsum_sQ :
          ∑ s ∈ (Finset.range (k + 3)).filter (fun s => s % p = r),
            (-1 : ℚ) ^ (s / p) * (s : ℚ) * (Nat.choose (k + 2) s : ℚ) =
          ((k : ℚ) + 2) * ((if 0 < r then C_val p k (r - 1) else -C_val p k (p - 1) : ℤ) : ℚ) := by
        exact_mod_cast hsum_s
      have hrecQ : (0 : ℚ) = (C_val p k r : ℚ) +
          ((if 0 < r then C_val p k (r - 1) else -C_val p k (p - 1) : ℤ) : ℚ) := by
        exact_mod_cast hrec
      rw [hsum_sQ]
      linear_combination ((k : ℚ) + 2) * hrecQ.symm
    have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    have hsum_b' :
        ∑ s ∈ (Finset.range (k + 3)).filter (fun s => s % p = r),
          (-1 : ℚ) ^ (s / p) * ((s / p : ℕ) : ℚ) * (Nat.choose (k + 2) s : ℚ) =
        -((k + 2 : ℚ) * (C_val p k r : ℚ)) / (p : ℚ) := by
      rw [eq_div_iff hpne, mul_comm]
      exact hsum_b
    rw [hsum_b']
    ring
  rw [hterm_k, hterm_k1]
  have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  field_simp [hpne]
  ring

private def C_ext (p k n : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n / p) * C_val p k (n % p)

private lemma C_ext_add_p {p : ℕ} (hp : 0 < p) (k n : ℕ) :
    C_ext p k (n + p) = -C_ext p k n := by
  unfold C_ext
  rw [Nat.add_div_right n hp, Nat.add_mod_right, pow_succ]
  ring

private lemma C_ext_recurrence {p : ℕ} (hp : 0 < p) (k n : ℕ) :
    C_ext p (k + 1) (n + 1) = C_ext p k (n + 1) + C_ext p k n := by
  unfold C_ext
  have hmod_lt : (n + 1) % p < p := Nat.mod_lt (n + 1) hp
  rw [C_val_recurrence hp k ((n + 1) % p) hmod_lt]
  split_ifs with hpos
  · have hdiv : (n + 1) / p = n / p := by
      have h1 : n + 1 = p * ((n + 1) / p) + (n + 1) % p := (Nat.div_add_mod (n + 1) p).symm
      have h2 : n = ((n + 1) % p - 1) + p * ((n + 1) / p) := by omega
      have hlt : (n + 1) % p - 1 < p := by omega
      conv_rhs => rw [h2]
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, zero_add]
    have hmod : n % p = (n + 1) % p - 1 := by
      have h1 : n + 1 = p * ((n + 1) / p) + (n + 1) % p := (Nat.div_add_mod (n + 1) p).symm
      have h2 : n = ((n + 1) % p - 1) + p * ((n + 1) / p) := by omega
      have hlt : (n + 1) % p - 1 < p := by omega
      conv_lhs => rw [h2]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hdiv, hmod, mul_add]
  · have hzero : (n + 1) % p = 0 := by omega
    have hdiv : (n + 1) / p = n / p + 1 := by
      have h1 : p ∣ n + 1 := Nat.dvd_of_mod_eq_zero hzero
      obtain ⟨q, hq⟩ := h1
      have hqpos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hqp
        · omega
        · exact hqp
      have hn : n = (p - 1) + p * (q - 1) := by
        have : p * (q - 1) + p = p * q := by rw [← mul_add_one, show q - 1 + 1 = q by omega]
        omega
      rw [hq, Nat.mul_div_cancel_left q hp]
      conv_rhs => rw [hn]
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega : p - 1 < p), zero_add]
      omega
    have hmod : n % p = p - 1 := by
      have h1 : p ∣ n + 1 := Nat.dvd_of_mod_eq_zero hzero
      obtain ⟨q, hq⟩ := h1
      have hqpos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hqp
        · omega
        · exact hqp
      have hn : n = (p - 1) + p * (q - 1) := by
        have : p * (q - 1) + p = p * q := by rw [← mul_add_one, show q - 1 + 1 = q by omega]
        omega
      conv_lhs => rw [hn]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
    rw [hdiv, hmod, mul_add, pow_succ]
    ring

private lemma C_val_eq_choose_of_lt {p k r : ℕ} (hk : k + 1 < p) (hr : r < p) :
    C_val p k r = (Nat.choose (k + 1) r : ℤ) := by
  unfold C_val
  by_cases hrk : r ≤ k + 1
  · have hmem : r ∈ (Finset.range (k + 2)).filter (fun s => s % p = r) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hrk, Nat.mod_eq_of_lt hr⟩
    rw [Finset.sum_eq_single r]
    · rw [Nat.div_eq_of_lt hr]; simp
    · intro s hs hne
      have hslt : s < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)) hk
      have hmod : s % p = r := (Finset.mem_filter.mp hs).2
      rw [Nat.mod_eq_of_lt hslt] at hmod
      exact absurd hmod hne
    · intro hnot
      exact absurd hmem hnot
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hrk), Nat.cast_zero]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hslt : s < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)) hk
    have hmod : s % p = r := (Finset.mem_filter.mp hs).2
    rw [Nat.mod_eq_of_lt hslt] at hmod
    have hsle : s ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
    omega

private lemma C_ext_block_invariant {p : ℕ} (hp : 3 ≤ p) :
    ∀ d : ℕ, ∃ r0 : ℕ,
      0 ≤ C_ext p (p - 2 + d) r0 ∧
      ∀ j : ℕ, 1 ≤ j → j < p → 0 < C_ext p (p - 2 + d) (r0 + j) := by
  have hppos : 0 < p := by omega
  intro d
  induction d with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · simp only [add_zero, C_ext, Nat.zero_div, pow_zero, one_mul, Nat.zero_mod]
      rw [C_val_eq_choose_of_lt (by omega) hppos, Nat.choose_zero_right]
      norm_num
    · intro j _ hjp
      simp only [add_zero, zero_add, C_ext, Nat.div_eq_of_lt hjp, pow_zero, one_mul,
        Nat.mod_eq_of_lt hjp]
      rw [C_val_eq_choose_of_lt (by omega) hjp]
      have hch : 0 < Nat.choose (p - 2 + 1) j := Nat.choose_pos (by omega)
      exact_mod_cast hch
  | succ d ih =>
    rcases ih with ⟨r0, hr0_nonneg, hr0_pos⟩
    have hk_eq : p - 2 + (d + 1) = (p - 2 + d) + 1 := by omega
    rw [hk_eq]
    have hmid_pos : ∀ j : ℕ, 1 ≤ j → j < p → 0 < C_ext p ((p - 2 + d) + 1) (r0 + j) := by
      intro j hj1 hjp
      have heq : r0 + j = (r0 + (j - 1)) + 1 := by omega
      rw [heq, C_ext_recurrence hppos]
      rw [← heq]
      have h1 : 0 < C_ext p (p - 2 + d) (r0 + j) := hr0_pos j hj1 hjp
      have h2 : 0 ≤ C_ext p (p - 2 + d) (r0 + (j - 1)) := by
        by_cases hj1' : j = 1
        · subst hj1'; simpa using hr0_nonneg
        · exact le_of_lt (hr0_pos (j - 1) (by omega) (by omega))
      linarith
    by_cases h0 : 0 ≤ C_ext p ((p - 2 + d) + 1) r0
    · exact ⟨r0, h0, hmid_pos⟩
    · refine ⟨r0 + 1, le_of_lt (hmid_pos 1 (by omega) (by omega)), ?_⟩
      intro j hj1 hjp
      by_cases hjlast : j < p - 1
      · have heq : r0 + 1 + j = r0 + (j + 1) := by omega
        rw [heq]
        exact hmid_pos (j + 1) (by omega) (by omega)
      · have hjeq : j = p - 1 := by omega
        subst hjeq
        have heq : r0 + 1 + (p - 1) = r0 + p := by omega
        rw [heq, C_ext_add_p hppos]
        linarith

private lemma C_ext_prev_ne_zero {p k : ℕ} (hp : 3 ≤ p) (hk : p - 1 ≤ k) (r0 : ℕ)
    (hzero : C_ext p k r0 = 0) :
    C_val p (k - 1) (r0 % p) ≠ 0 := by
  have hppos : 0 < p := by omega
  intro hval
  have hprev0 : C_ext p (k - 1) r0 = 0 := by
    unfold C_ext
    rw [hval, mul_zero]
  have hprev_p : C_ext p (k - 1) (r0 + p) = 0 := by
    rw [C_ext_add_p hppos, hprev0, neg_zero]
  have hcur_p : C_ext p k (r0 + p) = 0 := by
    rw [C_ext_add_p hppos, hzero, neg_zero]
  have hrec : C_ext p k (r0 + p) = C_ext p (k - 1) (r0 + p) + C_ext p (k - 1) (r0 + p - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hrp : r0 + p = (r0 + p - 1) + 1 := by omega
    conv_lhs => rw [hk1, hrp]
    rw [C_ext_recurrence hppos, ← hrp]
  have hprev_pm1 : C_ext p (k - 1) (r0 + p - 1) = 0 := by linarith
  have hk_prev : k - 1 = p - 2 + (k - (p - 1)) := by omega
  obtain ⟨r1, _, hr1_pos⟩ := C_ext_block_invariant hp (k - (p - 1))
  rw [← hk_prev] at hr1_pos
  have hnot_zero_of_mod_ne : ∀ a : ℕ, a % p ≠ r1 % p → C_ext p (k - 1) a ≠ 0 := by
    intro a hne
    have hdiff : ∃ j : ℕ, 1 ≤ j ∧ j < p ∧ (r1 + j) % p = a % p := by
      let j := (a % p + p - r1 % p) % p
      have hjlt : j < p := Nat.mod_lt _ hppos
      have hjpos : 1 ≤ j := by
        by_contra h0
        have hj0 : (a % p + p - r1 % p) % p = 0 := by dsimp [j] at h0; omega
        have hlt1 : a % p < p := Nat.mod_lt a hppos
        have hlt2 : r1 % p < p := Nat.mod_lt r1 hppos
        by_cases hge : r1 % p ≤ a % p
        · have : a % p + p - r1 % p = (a % p - r1 % p) + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hj0
          omega
        · have : a % p + p - r1 % p < p := by omega
          rw [Nat.mod_eq_of_lt this] at hj0
          omega
      refine ⟨j, hjpos, hjlt, ?_⟩
      have hlt1 : a % p < p := Nat.mod_lt a hppos
      have hlt2 : r1 % p < p := Nat.mod_lt r1 hppos
      have hmod1 : (r1 + j) % p = (r1 % p + j) % p := by
        rw [Nat.add_mod r1 j p, Nat.add_mod (r1 % p) j p, Nat.mod_mod r1 p]
      rw [hmod1]
      by_cases hge : r1 % p ≤ a % p
      · have hjval : j = a % p - r1 % p := by
          dsimp [j]
          have : a % p + p - r1 % p = (a % p - r1 % p) + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hjval, Nat.add_sub_cancel' hge, Nat.mod_eq_of_lt hlt1]
      · have hjval : j = a % p + p - r1 % p := by
          dsimp [j]
          rw [Nat.mod_eq_of_lt (by omega)]
        rw [hjval]
        have : r1 % p + (a % p + p - r1 % p) = a % p + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
    rcases hdiff with ⟨j, hj1, hjp, hmod⟩
    have hpos := hr1_pos j hj1 hjp
    unfold C_ext at hpos ⊢
    rw [hmod] at hpos
    intro ha
    have hc : C_val p (k - 1) (a % p) = 0 := by
      rcases mul_eq_zero.mp ha with hsign | hcv
      · exact absurd hsign (pow_ne_zero _ (by norm_num))
      · exact hcv
    rw [hc, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  by_cases hm1 : (r0 + p) % p = r1 % p
  · have hm2 : (r0 + p - 1) % p ≠ r1 % p := by
      intro hm2
      have h1 : (r0 + p - 1 + 1) % p = (r0 + p) % p := by
        congr 1; omega
      have h2 := add_one_mod_eq (r0 + p - 1) p
      rw [hm2] at h2
      rw [h1, hm1] at h2
      have hlt : r1 % p < p := Nat.mod_lt r1 hppos
      by_cases htop : r1 % p + 1 = p
      · rw [htop, Nat.mod_self] at h2; omega
      · have hlt2 : r1 % p + 1 < p := by omega
        rw [Nat.mod_eq_of_lt hlt2] at h2; omega
    exact hnot_zero_of_mod_ne (r0 + p - 1) hm2 hprev_pm1
  · exact hnot_zero_of_mod_ne (r0 + p) hm1 hprev_p

private lemma poly_eventually_sign (Q : Polynomial ℚ) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      (Q = 0 → Q.eval (q : ℚ) = 0) ∧
      (Q ≠ 0 → 0 < Q.leadingCoeff → 0 < Q.eval (q : ℚ)) ∧
      (Q ≠ 0 → Q.leadingCoeff < 0 → Q.eval (q : ℚ) < 0) := by
  by_cases hQ : Q = 0
  · refine ⟨0, fun q _ => ⟨fun _ => by simp [hQ], fun h => absurd hQ h, fun h => absurd hQ h⟩⟩
  · set d := Q.natDegree
    set L := |Q.leadingCoeff|
    have hLpos : 0 < L := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ)
    set M := ∑ i ∈ Finset.range d, |Q.coeff i|
    obtain ⟨N, hN⟩ := exists_nat_gt (M / L + 1)
    refine ⟨max N 1, fun q hq => ?_⟩
    have hqN : (N : ℚ) ≤ (q : ℚ) := by exact_mod_cast le_trans (le_max_left N 1) hq
    have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast le_trans (le_max_right N 1) hq
    have hqpos : (0 : ℚ) < (q : ℚ) := by linarith
    have heval : Q.eval (q : ℚ) =
        Q.leadingCoeff * (q : ℚ) ^ d + ∑ i ∈ Finset.range d, Q.coeff i * (q : ℚ) ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have hbound : |∑ i ∈ Finset.range d, Q.coeff i * (q : ℚ) ^ i| < L * (q : ℚ) ^ d := by
      by_cases hd0 : d = 0
      · rw [hd0]
        simp [hLpos]
      · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
        have htri : |∑ i ∈ Finset.range d, Q.coeff i * (q : ℚ) ^ i| ≤
            M * (q : ℚ) ^ (d - 1) := by
          calc |∑ i ∈ Finset.range d, Q.coeff i * (q : ℚ) ^ i|
              ≤ ∑ i ∈ Finset.range d, |Q.coeff i * (q : ℚ) ^ i| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ Finset.range d, |Q.coeff i| * (q : ℚ) ^ (d - 1) := by
                refine Finset.sum_le_sum fun i hi => ?_
                rw [abs_mul, abs_pow, abs_of_pos hqpos]
                have hile : i ≤ d - 1 := by
                  have := Finset.mem_range.mp hi
                  omega
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 hile) (abs_nonneg _)
            _ = M * (q : ℚ) ^ (d - 1) := (Finset.sum_mul _ _ _).symm
        have hMlt : M < L * (q : ℚ) := by
          have h1 : M / L < (q : ℚ) := by linarith
          rw [mul_comm]
          exact (div_lt_iff₀ hLpos).mp h1
        have hpow_eq : (q : ℚ) ^ d = (q : ℚ) * (q : ℚ) ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        have hqpow_pos : 0 < (q : ℚ) ^ (d - 1) := pow_pos hqpos (d - 1)
        calc |∑ i ∈ Finset.range d, Q.coeff i * (q : ℚ) ^ i|
            ≤ M * (q : ℚ) ^ (d - 1) := htri
          _ < (L * (q : ℚ)) * (q : ℚ) ^ (d - 1) := mul_lt_mul_of_pos_right hMlt hqpow_pos
          _ = L * (q : ℚ) ^ d := by rw [hpow_eq]; ring
    refine ⟨fun h => absurd h hQ, fun _ hpos => ?_, fun _ hneg => ?_⟩
    · have hL : L = Q.leadingCoeff := abs_of_pos hpos
      rw [hL] at hbound
      have hab := abs_lt.mp hbound
      linarith
    · have hL : L = -Q.leadingCoeff := abs_of_neg hneg
      rw [hL] at hbound
      have hab := abs_lt.mp hbound
      linarith

private lemma int_sign_of_rat_eq {z : ℤ} {x : ℚ} (h : (z : ℚ) = x) :
    (x = 0 → Int.sign z = 0) ∧
    (0 < x → Int.sign z = 1) ∧
    (x < 0 → Int.sign z = -1) := by
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · have hz : z = 0 := by exact_mod_cast (h.trans hx)
    rw [hz, Int.sign_zero]
  · have hz : 0 < z := by exact_mod_cast (h.symm ▸ hx)
    exact Int.sign_eq_one_of_pos hz
  · have hz : z < 0 := by exact_mod_cast (h.symm ▸ hx)
    exact Int.sign_eq_neg_one_of_neg hz

private lemma exists_uniform_Q_bound (p k : ℕ) :
    ∃ Q0 : ℕ, k + 1 ≤ Q0 ∧ ∀ r : ℕ, r < p → ∀ q : ℕ, Q0 ≤ q →
      (Q_poly p k r = 0 → (Q_poly p k r).eval (q : ℚ) = 0) ∧
      (Q_poly p k r ≠ 0 → 0 < (Q_poly p k r).leadingCoeff → 0 < (Q_poly p k r).eval (q : ℚ)) ∧
      (Q_poly p k r ≠ 0 → (Q_poly p k r).leadingCoeff < 0 → (Q_poly p k r).eval (q : ℚ) < 0) := by
  choose N hN using fun r : ℕ => poly_eventually_sign (Q_poly p k r)
  refine ⟨max (k + 1) ((Finset.range p).sup N), le_max_left _ _, fun r hr q hq => ?_⟩
  have hrN : N r ≤ q := by
    refine le_trans (Finset.le_sup (f := N) (Finset.mem_range.mpr hr)) ?_
    exact le_trans (le_max_right _ _) hq
  exact hN r q hrN

private noncomputable def polySign (Q : Polynomial ℚ) : ℤ :=
  if Q = 0 then 0 else if 0 < Q.leadingCoeff then 1 else -1

private lemma signAt_eventually_eq_polySign {m : ℕ} (hm : 0 < m) (heven : Even m) (k : ℕ) :
    ∃ Q0 : ℕ, k + 1 ≤ Q0 ∧ ∀ n : ℕ, Q0 * (m + 1) ≤ n →
      signAtFn m k n = (-1 : ℤ) ^ (n / (m + 1)) * polySign (Q_poly (m + 1) k (n % (m + 1))) := by
  set p := m + 1
  have hppos : 0 < p := Nat.succ_pos m
  obtain ⟨Q0, hQ0k, hQ0⟩ := exists_uniform_Q_bound p k
  refine ⟨Q0, hQ0k, fun n hn => ?_⟩
  set q := n / p
  set r := n % p
  have hr : r < p := Nat.mod_lt n hppos
  have hqq : Q0 ≤ q := (Nat.le_div_iff_mul_le hppos).mpr hn
  have hne : n = q * p + r := by
    have := Nat.div_add_mod n p
    rw [mul_comm] at this
    exact this.symm
  have heval := weightedSum_eq_Q_poly_eval hm heven k q r hr (le_trans hQ0k hqq)
  rw [← hne] at heval
  rcases hQ0 r hr q hqq with ⟨h0, hpos, hneg⟩
  have hsign := int_sign_of_rat_eq heval
  unfold signAtFn polySign
  by_cases hQz : Q_poly p k r = 0
  · simp only [hQz, ↓reduceIte, mul_zero]
    exact hsign.1 (by rw [h0 hQz, mul_zero])
  · simp only [hQz, ↓reduceIte]
    have hlcne : (Q_poly p k r).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQz
    by_cases hlc : 0 < (Q_poly p k r).leadingCoeff
    · simp only [hlc, ↓reduceIte, mul_one]
      have hEv : 0 < (Q_poly p k r).eval (q : ℚ) := hpos hQz hlc
      rcases Nat.even_or_odd q with hqev | hqod
      · rw [hqev.neg_one_pow]
        have hEv' : 0 < (-1 : ℚ) ^ q * (Q_poly p k r).eval (q : ℚ) := by
          rw [hqev.neg_one_pow, one_mul]; exact hEv
        exact hsign.2.1 hEv'
      · rw [hqod.neg_one_pow]
        have hEv' : (-1 : ℚ) ^ q * (Q_poly p k r).eval (q : ℚ) < 0 := by
          rw [hqod.neg_one_pow]; linarith
        exact hsign.2.2 hEv'
    · have hlcneg : (Q_poly p k r).leadingCoeff < 0 := lt_of_le_of_ne (le_of_not_gt hlc) hlcne
      simp only [hlc, ↓reduceIte]
      have hEv : (Q_poly p k r).eval (q : ℚ) < 0 := hneg hQz hlcneg
      rcases Nat.even_or_odd q with hqev | hqod
      · rw [hqev.neg_one_pow, one_mul]
        have hEv' : (-1 : ℚ) ^ q * (Q_poly p k r).eval (q : ℚ) < 0 := by
          rw [hqev.neg_one_pow, one_mul]; exact hEv
        exact hsign.2.2 hEv'
      · rw [hqod.neg_one_pow]
        have hEv' : 0 < (-1 : ℚ) ^ q * (Q_poly p k r).eval (q : ℚ) := by
          rw [hqod.neg_one_pow]; linarith
        exact hsign.2.1 hEv'

private lemma polySign_eq_of_C_pos {p k r : ℕ} (hC : 0 < C_val p k r) :
    polySign (Q_poly p k r) = 1 := by
  have hck : (Q_poly p k r).coeff k = (C_val p k r : ℚ) := Q_poly_coeff_k p k r
  have hck_pos : (0 : ℚ) < (Q_poly p k r).coeff k := by rw [hck]; exact_mod_cast hC
  have hQne : Q_poly p k r ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hck_pos; exact lt_irrefl 0 hck_pos
  have hdeg : (Q_poly p k r).natDegree = k :=
    le_antisymm (Q_poly_natDegree_le p k r) (Polynomial.le_natDegree_of_ne_zero (ne_of_gt hck_pos))
  have hlc : (Q_poly p k r).leadingCoeff = (Q_poly p k r).coeff k := by
    rw [Polynomial.leadingCoeff, hdeg]
  unfold polySign
  simp [hQne, hlc, hck_pos]

private lemma polySign_eq_of_C_neg {p k r : ℕ} (hC : C_val p k r < 0) :
    polySign (Q_poly p k r) = -1 := by
  have hck : (Q_poly p k r).coeff k = (C_val p k r : ℚ) := Q_poly_coeff_k p k r
  have hck_neg : (Q_poly p k r).coeff k < 0 := by rw [hck]; exact_mod_cast hC
  have hQne : Q_poly p k r ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hck_neg; exact lt_irrefl 0 hck_neg
  have hdeg : (Q_poly p k r).natDegree = k :=
    le_antisymm (Q_poly_natDegree_le p k r) (Polynomial.le_natDegree_of_ne_zero (ne_of_lt hck_neg))
  have hlc : (Q_poly p k r).leadingCoeff = (Q_poly p k r).coeff k := by
    rw [Polynomial.leadingCoeff, hdeg]
  unfold polySign
  have hnot : ¬ (0 < (Q_poly p k r).leadingCoeff) := by rw [hlc]; exact not_lt.mpr (le_of_lt hck_neg)
  simp [hQne, hnot]

private lemma Q_poly_eq_zero_of_lt {p k r : ℕ} (hk : k + 1 < r) (hr : r < p) :
    Q_poly p k r = 0 := by
  unfold Q_poly
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hemp : (Finset.range (j + 2)).filter (fun s => s % p = r) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro s hs
    have hslt : s < p := by
      have := Finset.mem_range.mp hs
      omega
    rw [Nat.mod_eq_of_lt hslt]
    have := Finset.mem_range.mp hs
    omega
  rw [hemp, Finset.sum_empty, smul_zero]

private lemma polySign_ne_zero_of_C_zero {p k r : ℕ} (hp : 3 ≤ p) (hk : 1 ≤ k) (hr : r < p)
    (hC : C_val p k r = 0) (hCprev : C_val p (k - 1) r ≠ 0) :
    polySign (Q_poly p k r) = 1 ∨ polySign (Q_poly p k r) = -1 := by
  have hppos : 0 < p := by omega
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hcoeff := Q_poly_coeff_k_sub_one_of_C_zero hppos k' r hr hC
  have hne : (Q_poly p (k' + 1) r).coeff k' ≠ 0 := by
    rw [hcoeff]
    have hp2 : (2 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 2 < p)
    have hnum_pos : (0 : ℚ) < ((k' : ℚ) + 1) * ((k' : ℚ) + 2) * ((p : ℚ) - 2) := by
      have h1 : (0 : ℚ) < (k' : ℚ) + 1 := by positivity
      have h2 : (0 : ℚ) < (k' : ℚ) + 2 := by positivity
      have h3 : (0 : ℚ) < (p : ℚ) - 2 := by linarith
      exact mul_pos (mul_pos h1 h2) h3
    have hden_pos : (0 : ℚ) < 2 * (p : ℚ) := by linarith
    have hfrac_pos : (0 : ℚ) < (((k' : ℚ) + 1) * ((k' : ℚ) + 2) * ((p : ℚ) - 2)) / (2 * (p : ℚ)) :=
      div_pos hnum_pos hden_pos
    have h2 : (C_val p k' r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by simpa using hCprev)
    exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hfrac_pos)) h2
  have hQne : Q_poly p (k' + 1) r ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hne; exact hne rfl
  unfold polySign
  simp only [hQne, ↓reduceIte]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma block_pattern_of_ge {m k : ℕ} (hm : 0 < m) (heven : Even m) (hk : m ≤ k) :
    ∃ start : ℕ, ∀ j : ℕ,
      signAtFn m k (start + j) = if j % (2 * (m + 1)) < m + 1 then (1 : ℤ) else -1 := by
  set p := m + 1
  have hp3 : 3 ≤ p := by
    rcases heven with ⟨t, ht⟩
    omega
  have hppos : 0 < p := by omega
  obtain ⟨Q0, _, hQ0⟩ := signAt_eventually_eq_polySign hm heven k
  have hk_eq : k = p - 2 + (k - (p - 2)) := by omega
  obtain ⟨r0, hr0_nonneg, hr0_pos⟩ := C_ext_block_invariant hp3 (k - (p - 2))
  rw [← hk_eq] at hr0_nonneg hr0_pos
  set extSign : ℕ → ℤ := fun n => (-1 : ℤ) ^ (n / p) * polySign (Q_poly p k (n % p))
  have hext_add_p : ∀ n : ℕ, extSign (n + p) = -extSign n := fun n => by
    dsimp [extSign]
    rw [Nat.add_div_right n hppos, Nat.add_mod_right, pow_succ]
    ring
  have hext_add_2p : ∀ n : ℕ, extSign (n + 2 * p) = extSign n := fun n => by
    have : n + 2 * p = (n + p) + p := by omega
    rw [this, hext_add_p, hext_add_p, neg_neg]
  have hext_of_C_pos : ∀ n : ℕ, 0 < C_ext p k n → extSign n = 1 := by
    intro n hpos
    dsimp [extSign]
    unfold C_ext at hpos
    rcases Nat.even_or_odd (n / p) with hev | hod
    · rw [hev.neg_one_pow, one_mul] at hpos ⊢
      exact polySign_eq_of_C_pos hpos
    · rw [hod.neg_one_pow] at hpos ⊢
      have hneg : C_val p k (n % p) < 0 := by linarith
      rw [polySign_eq_of_C_neg hneg]
      ring
  have hmid : ∀ j : ℕ, 1 ≤ j → j < p → extSign (r0 + j) = 1 :=
    fun j hj1 hjp => hext_of_C_pos (r0 + j) (hr0_pos j hj1 hjp)
  have hr0_nonzero : extSign r0 = 1 ∨ extSign r0 = -1 := by
    rcases lt_or_eq_of_le hr0_nonneg with hpos | hzero
    · exact Or.inl (hext_of_C_pos r0 hpos)
    · have hC0 : C_val p k (r0 % p) = 0 := by
        unfold C_ext at hzero
        rcases mul_eq_zero.mp hzero.symm with hs | hc
        · exact absurd hs (pow_ne_zero _ (by norm_num))
        · exact hc
      have hprev := C_ext_prev_ne_zero hp3 (by omega : p - 1 ≤ k) r0 hzero.symm
      have hps := polySign_ne_zero_of_C_zero hp3 (by omega : 1 ≤ k) (Nat.mod_lt r0 hppos) hC0 hprev
      dsimp [extSign]
      rcases Nat.even_or_odd (r0 / p) with hev | hod <;> rcases hps with h1 | h1
      · rw [hev.neg_one_pow, h1]; exact Or.inl (by ring)
      · rw [hev.neg_one_pow, h1]; exact Or.inr (by ring)
      · rw [hod.neg_one_pow, h1]; exact Or.inr (by ring)
      · rw [hod.neg_one_pow, h1]; exact Or.inl (by ring)
  have hbase : ∃ s0 : ℕ, ∀ j : ℕ, j < p → extSign (s0 + j) = 1 := by
    rcases hr0_nonzero with h1 | hm1
    · refine ⟨r0, fun j hjp => ?_⟩
      by_cases hj0 : j = 0
      · subst hj0; simpa using h1
      · exact hmid j (Nat.pos_of_ne_zero hj0) hjp
    · refine ⟨r0 + 1, fun j hjp => ?_⟩
      by_cases hjlast : j < p - 1
      · have heq : r0 + 1 + j = r0 + (j + 1) := by omega
        rw [heq]
        exact hmid (j + 1) (by omega) (by omega)
      · have hjeq : j = p - 1 := by omega
        have heq : r0 + 1 + j = r0 + p := by omega
        rw [heq, hext_add_p, hm1]
        norm_num
  obtain ⟨s0, hs0⟩ := hbase
  refine ⟨s0 + 2 * p * Q0, fun j => ?_⟩
  have hge : Q0 * p ≤ s0 + 2 * p * Q0 + j := by nlinarith
  rw [hQ0 _ hge]
  change extSign (s0 + 2 * p * Q0 + j) = if j % (2 * p) < p then 1 else -1
  have hper : ∀ a b : ℕ, extSign (a + b * (2 * p)) = extSign a := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      have : a + (b + 1) * (2 * p) = (a + b * (2 * p)) + 2 * p := by ring
      rw [this, hext_add_2p, ih]
  have hshift : extSign (s0 + 2 * p * Q0 + j) = extSign (s0 + j % (2 * p)) := by
    have hjdiv : j = j % (2 * p) + (j / (2 * p)) * (2 * p) := by
      have := Nat.div_add_mod j (2 * p)
      linarith
    have heq : s0 + 2 * p * Q0 + j = (s0 + j % (2 * p)) + (Q0 + j / (2 * p)) * (2 * p) := by
      linarith
    rw [heq, hper]
  rw [hshift]
  split_ifs with hlt
  · exact hs0 (j % (2 * p)) hlt
  · have hjlt2p : j % (2 * p) < 2 * p := Nat.mod_lt j (by omega)
    have hrem_lt : j % (2 * p) - p < p := by omega
    have heq : s0 + j % (2 * p) = (s0 + (j % (2 * p) - p)) + p := by omega
    rw [heq, hext_add_p, hs0 _ hrem_lt]

theorem wishpool_solution : wishpool_target_prop := by
  intro m k hm heven
  dsimp only
  change (0 < 2 * (m + 1) ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → signAtFn m k (n + 2 * (m + 1)) = signAtFn m k n) ∧
    (∀ d : ℕ, (0 < d ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → signAtFn m k (n + d) = signAtFn m k n) →
      2 * (m + 1) ≤ d) ∧
    (2 * (m + 1) ≤ k → ∃ start : ℕ, ∀ j : ℕ,
      signAtFn m k (start + j) = if j % (2 * (m + 1)) < m + 1 then (1 : ℤ) else -1)
  set p := m + 1
  have hp3 : 3 ≤ p := by
    rcases heven with ⟨t, ht⟩
    omega
  have hppos : 0 < p := by omega
  obtain ⟨Q0, _, hQ0⟩ := signAt_eventually_eq_polySign hm heven k
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by omega, Q0 * p, fun n hn => ?_⟩
    have hn2 : Q0 * p ≤ n + 2 * p := le_trans hn (Nat.le_add_right n (2 * p))
    rw [hQ0 n hn, hQ0 (n + 2 * p) hn2]
    have hdiv : (n + 2 * p) / p = n / p + 2 := by
      have : n + 2 * p = n + p * 2 := by ring
      rw [this, Nat.add_mul_div_left n 2 hppos]
    have hmod : (n + 2 * p) % p = n % p := by
      have : n + 2 * p = n + p * 2 := by ring
      rw [this, Nat.add_mul_mod_self_left]
    rw [hdiv, hmod, pow_add]
    norm_num
    rfl
  · intro d ⟨hdpos, Nd, hNd⟩
    by_contra hlt
    have hdlt : d < 2 * p := Nat.lt_of_not_ge hlt
    by_cases hkm : m ≤ k
    · obtain ⟨start, hstart⟩ := block_pattern_of_ge hm heven hkm
      set s := start + 2 * p * Nd
      have hs_ge : Nd ≤ s := by
        have h1 : Nd ≤ 2 * p * Nd := Nat.le_mul_of_pos_left Nd (by omega)
        dsimp [s]
        omega
      have hpat : ∀ j : ℕ, signAtFn m k (s + j) = if j % (2 * p) < p then (1 : ℤ) else -1 := by
        intro j
        have heq : s + j = start + (2 * p * Nd + j) := by dsimp [s]; ring
        rw [heq, hstart]
        have hmod : (2 * p * Nd + j) % (2 * p) = j % (2 * p) := by
          rw [add_comm, Nat.add_mul_mod_self_left]
        rw [hmod]
      by_cases hdp : d ≤ p
      · have heq := hNd (s + (p - 1)) (by omega)
        have h1 : signAtFn m k (s + (p - 1)) = 1 := by
          rw [hpat (p - 1), Nat.mod_eq_of_lt (by omega : p - 1 < 2 * p)]
          simp [show p - 1 < p by omega]
        have h2 : signAtFn m k (s + (p - 1) + d) = -1 := by
          rw [add_assoc, hpat (p - 1 + d), Nat.mod_eq_of_lt (by omega : p - 1 + d < 2 * p)]
          simp [show ¬ (p - 1 + d < p) by omega]
        omega
      · have heq := hNd s hs_ge
        have h1 : signAtFn m k s = 1 := by
          have := hpat 0
          simp only [add_zero, Nat.zero_mod, hppos, ↓reduceIte] at this
          exact this
        have h2 : signAtFn m k (s + d) = -1 := by
          rw [hpat d, Nat.mod_eq_of_lt hdlt]
          simp [show ¬ (d < p) by omega]
        omega
    · have hklt : k + 1 < p := by omega
      set s := 2 * p * max Q0 Nd
      have hsQ0 : Q0 * p ≤ s := by
        have h1 : Q0 ≤ max Q0 Nd := le_max_left Q0 Nd
        have h2 : Q0 * p ≤ max Q0 Nd * p := Nat.mul_le_mul_right p h1
        have h3 : max Q0 Nd * p ≤ 2 * (max Q0 Nd * p) := Nat.le_mul_of_pos_left _ (by omega)
        dsimp [s]
        linarith
      have hsNd : Nd ≤ s := by
        have h1 : Nd ≤ max Q0 Nd := le_max_right Q0 Nd
        have h2 : max Q0 Nd ≤ 2 * p * max Q0 Nd := Nat.le_mul_of_pos_left _ (by omega)
        dsimp [s]
        omega
      have hsign_of_lt2p : ∀ j : ℕ, j < 2 * p →
          signAtFn m k (s + j) =
            if j ≤ k + 1 then 1
            else if j < p then 0
            else if j ≤ p + k + 1 then -1
            else 0 := by
        intro j hj2p
        have hsj : Q0 * p ≤ s + j := le_trans hsQ0 (Nat.le_add_right s j)
        rw [hQ0 (s + j) hsj]
        have hdiv : (s + j) / p = 2 * max Q0 Nd + j / p := by
          have : s + j = j + p * (2 * max Q0 Nd) := by dsimp [s]; ring
          rw [this, Nat.add_mul_div_left _ _ hppos, add_comm]
        have hmod : (s + j) % p = j % p := by
          have : s + j = j + p * (2 * max Q0 Nd) := by dsimp [s]; ring
          rw [this, Nat.add_mul_mod_self_left]
        rw [hdiv, hmod, pow_add, pow_mul]
        norm_num
        by_cases hj1 : j ≤ k + 1
        · have hjp : j < p := by omega
          rw [Nat.div_eq_of_lt hjp, Nat.mod_eq_of_lt hjp, pow_zero, one_mul]
          simp only [hj1, ↓reduceIte]
          apply polySign_eq_of_C_pos
          rw [C_val_eq_choose_of_lt hklt hjp]
          exact_mod_cast Nat.choose_pos hj1
        · by_cases hjp : j < p
          · rw [Nat.div_eq_of_lt hjp, Nat.mod_eq_of_lt hjp, pow_zero, one_mul]
            simp only [hj1, hjp, ↓reduceIte]
            rw [Q_poly_eq_zero_of_lt (by omega) hjp]
            simp [polySign]
          · have hjdiv : j / p = 1 := by
              have : j = (j - p) + p * 1 := by omega
              conv_lhs => rw [this]
              rw [Nat.add_mul_div_left _ _ hppos, Nat.div_eq_of_lt (by omega : j - p < p),
                zero_add]
            have hjmod : j % p = j - p := by
              have : j = (j - p) + p * 1 := by omega
              conv_lhs => rw [this]
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : j - p < p)]
            rw [hjdiv, hjmod, pow_one]
            simp only [hj1, hjp, ↓reduceIte]
            by_cases hj2 : j ≤ p + k + 1
            · simp only [hj2, ↓reduceIte]
              have hps : polySign (Q_poly p k (j - p)) = 1 := by
                apply polySign_eq_of_C_pos
                rw [C_val_eq_choose_of_lt hklt (by omega)]
                exact_mod_cast Nat.choose_pos (by omega : j - p ≤ k + 1)
              rw [hps]; ring
            · simp only [hj2, ↓reduceIte]
              rw [Q_poly_eq_zero_of_lt (by omega) (by omega)]
              simp [polySign]
      by_cases hdp : d ≤ p
      · have heq := hNd (s + (k + 1)) (by omega)
        have h1 : signAtFn m k (s + (k + 1)) = 1 := by
          rw [hsign_of_lt2p (k + 1) (by omega)]
          simp
        have h2 : signAtFn m k (s + (k + 1) + d) ≠ 1 := by
          rw [add_assoc, hsign_of_lt2p (k + 1 + d) (by omega)]
          have hnot : ¬ (k + 1 + d ≤ k + 1) := by omega
          simp only [hnot, ↓reduceIte]
          split_ifs <;> norm_num
        omega
      · have heq := hNd s hsNd
        have h1 : signAtFn m k s = 1 := by
          have := hsign_of_lt2p 0 (by omega)
          simp only [add_zero, Nat.zero_le, ↓reduceIte] at this
          exact this
        have h2 : signAtFn m k (s + d) ≠ 1 := by
          rw [hsign_of_lt2p d hdlt]
          have hnot : ¬ (d ≤ k + 1) := by omega
          simp only [hnot, ↓reduceIte]
          split_ifs <;> norm_num
        omega
  · intro hk
    exact block_pattern_of_ge hm heven (by omega)
