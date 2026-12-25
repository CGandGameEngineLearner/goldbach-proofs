import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Ring

private def colT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def colTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => colT y) k
private def colW (n x : ℕ) : Finset ℕ := (Finset.range n).filter (fun i => colTn i x % 2 = 1)

private lemma colTn_succ_shift : ∀ j x : ℕ, colTn (j + 1) x = colTn j (colT x)
  | 0, _ => rfl
  | j + 1, x => by
    change colT (colTn (j + 1) x) = colT (colTn j (colT x))
    rw [colTn_succ_shift j x]

private lemma parity_step (k u v : ℕ) (hpar : u % 2 = v % 2)
    (hmod : Nat.ModEq (2 ^ k) (colT u) (colT v)) : Nat.ModEq (2 ^ (k + 1)) u v := by
  have h2 : Nat.ModEq (2 ^ (k + 1)) (2 * colT u) (2 * colT v) := by
    have hm := hmod.mul_left' 2
    rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring] at hm
    exact hm
  unfold colT at h2
  by_cases hu : u % 2 = 0
  · have hv : v % 2 = 0 := hpar.symm.trans hu
    rw [if_pos hu, if_pos hv] at h2
    have hu2 : 2 * (u / 2) = u := by omega
    have hv2 : 2 * (v / 2) = v := by omega
    rw [hu2, hv2] at h2
    exact h2
  · have hv : v % 2 ≠ 0 := by omega
    rw [if_neg hu, if_neg hv] at h2
    have hu2 : 2 * ((3 * u + 1) / 2) = 3 * u + 1 := by omega
    have hv2 : 2 * ((3 * v + 1) / 2) = 3 * v + 1 := by omega
    rw [hu2, hv2] at h2
    have h3 : Nat.ModEq (2 ^ (k + 1)) (3 * u) (3 * v) := Nat.ModEq.add_right_cancel' 1 h2
    have hcop : Nat.Coprime (2 ^ (k + 1)) 3 := (show Nat.Coprime 2 3 by decide).pow_left (k + 1)
    exact Nat.ModEq.cancel_left_of_coprime hcop h3

private lemma mod_of_code_eq : ∀ k u v : ℕ, colW k u = colW k v → Nat.ModEq (2 ^ k) u v
  | 0, u, v, _ => Nat.modEq_one
  | k + 1, u, v, hW => by
    have hpar : u % 2 = v % 2 := by
      have h0 : (0 ∈ colW (k + 1) u) ↔ (0 ∈ colW (k + 1) v) := by rw [hW]
      have hu0 : (0 ∈ colW (k + 1) u) ↔ u % 2 = 1 := by
        unfold colW; rw [Finset.mem_filter, Finset.mem_range]; simp [colTn]
      have hv0 : (0 ∈ colW (k + 1) v) ↔ v % 2 = 1 := by
        unfold colW; rw [Finset.mem_filter, Finset.mem_range]; simp [colTn]
      rw [hu0, hv0] at h0
      omega
    have hWt : colW k (colT u) = colW k (colT v) := by
      ext j
      simp only [colW, Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hj, hp⟩
      · refine ⟨hj, ?_⟩
        have hmem : j + 1 ∈ colW (k + 1) u := by
          simp only [colW, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by rw [colTn_succ_shift]; exact hp⟩
        rw [hW] at hmem
        have hp' := (Finset.mem_filter.mp hmem).2
        rw [colTn_succ_shift] at hp'
        exact hp'
      · refine ⟨hj, ?_⟩
        have hmem : j + 1 ∈ colW (k + 1) v := by
          simp only [colW, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by rw [colTn_succ_shift]; exact hp⟩
        rw [← hW] at hmem
        have hp' := (Finset.mem_filter.mp hmem).2
        rw [colTn_succ_shift] at hp'
        exact hp'
    exact parity_step k u v hpar (mod_of_code_eq k (colT u) (colT v) hWt)


private lemma colTn_lt_two_pow3 (n x : ℕ) (hx : x < 2 ^ (n + 1)) :
    ∀ i : ℕ, i ≤ n → colTn i x < 2 * 3 ^ (colW i x).card * 2 ^ (n - i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : colW 0 x = ∅ := by simp [colW]
    simp only [colTn, h0, Finset.card_empty, pow_zero, mul_one, Nat.sub_zero]
    rw [pow_succ'] at hx
    exact hx
  | succ m ih =>
    intro hm
    have ihm := ih (by omega)
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    rw [hsub, pow_succ'] at ihm
    have hnot : m ∉ colW m x := by simp [colW]
    have hWsucc : colW (m + 1) x = if colTn m x % 2 = 1 then insert m (colW m x) else colW m x := by
      unfold colW; rw [Finset.range_add_one, Finset.filter_insert]
    change colT (colTn m x) < 2 * 3 ^ (colW (m + 1) x).card * 2 ^ (n - (m + 1))
    unfold colT
    by_cases hev : colTn m x % 2 = 0
    · have hnotodd : ¬ (colTn m x % 2 = 1) := by omega
      rw [if_pos hev, hWsucc, if_neg hnotodd]
      have hre : 2 * 3 ^ (colW m x).card * (2 * 2 ^ (n - (m + 1))) =
          2 * (2 * 3 ^ (colW m x).card * 2 ^ (n - (m + 1))) := by ring
      rw [hre] at ihm
      omega
    · have hodd : colTn m x % 2 = 1 := by omega
      rw [if_neg hev, hWsucc, if_pos hodd, Finset.card_insert_of_notMem hnot]
      have hre : 2 * 3 ^ (colW m x).card * (2 * 2 ^ (n - (m + 1))) =
          2 * (2 * 3 ^ (colW m x).card * 2 ^ (n - (m + 1))) := by ring
      have hre2 : 2 * 3 ^ ((colW m x).card + 1) * 2 ^ (n - (m + 1)) =
          3 * (2 * 3 ^ (colW m x).card * 2 ^ (n - (m + 1))) := by rw [pow_succ]; ring
      rw [hre] at ihm
      rw [hre2]
      omega


private lemma shift_aux_ew :
    ∀ k r q : ℕ, colW k (r + 2 ^ k * q) = colW k r ∧ colTn k (r + 2 ^ k * q) = colTn k r + 3 ^ (colW k r).card * q
  | 0, r, q => by
    have h0 : ∀ y, colW 0 y = ∅ := fun y => by simp [colW]
    simp [colTn, h0]
  | k + 1, r, q => by
    have hpow : r + 2 ^ (k + 1) * q = r + 2 ^ k * (2 * q) := by ring
    obtain ⟨hW, hT⟩ := shift_aux_ew k r (2 * q)
    rw [← hpow] at hW hT
    have hT' : colTn k (r + 2 ^ (k + 1) * q) = colTn k r + 2 * (3 ^ (colW k r).card * q) := by rw [hT]; ring
    have hpar : colTn k (r + 2 ^ (k + 1) * q) % 2 = colTn k r % 2 := by rw [hT']; omega
    have hW1 : colW (k + 1) (r + 2 ^ (k + 1) * q) = colW (k + 1) r := by
      ext i; simp only [colW, Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hi, hp⟩
      · refine ⟨hi, ?_⟩
        by_cases hik : i < k
        · have hmem : i ∈ colW k (r + 2 ^ (k + 1) * q) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hik, hp⟩
          rw [hW] at hmem; exact (Finset.mem_filter.mp hmem).2
        · have heq : i = k := by omega
          subst heq; rw [← hpar]; exact hp
      · refine ⟨hi, ?_⟩
        by_cases hik : i < k
        · have hmem : i ∈ colW k r := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hik, hp⟩
          rw [← hW] at hmem; exact (Finset.mem_filter.mp hmem).2
        · have heq : i = k := by omega
          subst heq; rw [hpar]; exact hp
    refine ⟨hW1, ?_⟩
    change colT (colTn k (r + 2 ^ (k + 1) * q)) = colT (colTn k r) + 3 ^ (colW (k + 1) r).card * q
    have hnot : k ∉ colW k r := by simp [colW]
    have hWsucc : colW (k + 1) r = if colTn k r % 2 = 1 then insert k (colW k r) else colW k r := by
      unfold colW; rw [Finset.range_add_one, Finset.filter_insert]
    unfold colT
    by_cases hev : colTn k r % 2 = 0
    · have hnotodd : ¬ (colTn k r % 2 = 1) := by omega
      have hK : (colW (k + 1) r).card = (colW k r).card := by rw [hWsucc, if_neg hnotodd]
      rw [hK, if_pos (by rw [hpar]; exact hev), if_pos hev, hT']; omega
    · have hodd : colTn k r % 2 = 1 := by omega
      have hK : (colW (k + 1) r).card = (colW k r).card + 1 := by
        rw [hWsucc, if_pos hodd, Finset.card_insert_of_notMem hnot]
      rw [hK, if_neg (by rw [hpar]; exact hev), if_neg hev, hT', pow_succ]
      have hmul : 3 * (colTn k r + 2 * (3 ^ (colW k r).card * q)) + 1 =
          (3 * colTn k r + 1) + 2 * (3 ^ (colW k r).card * 3 * q) := by ring
      rw [hmul]; omega

private lemma aligned_block_bound (k q : ℕ) (B : Finset ℕ)
    (hB : ∀ n ∈ B, q * 2 ^ k ≤ n ∧ n < (q + 1) * 2 ^ k)
    (hinj : Set.InjOn (colTn k) (B : Set ℕ)) :
    B.card ≤ ∑ s ∈ Finset.range (k + 1), min (k.choose s) (2 * 3 ^ s) := by
  have hpart : B.card = ∑ s ∈ Finset.range (k + 1), (B.filter (fun n => (colW k n).card = s)).card := by
    have hmaps : ∀ n ∈ B, (colW k n).card ∈ Finset.range (k + 1) := by
      intro n _
      have hle : (colW k n).card ≤ k := by
        calc (colW k n).card ≤ (Finset.range k).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = k := Finset.card_range k
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.card_biUnion]
    · congr 1
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hn; exact ⟨(colW k n).card, hmaps n hn, hn, rfl⟩
      · rintro ⟨_, _, hn, _⟩; exact hn
    · intro s1 _ s2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
  rw [hpart]
  apply Finset.sum_le_sum
  intro s _
  let Bs := B.filter (fun n => (colW k n).card = s)
  apply le_min
  · -- Bound 1: Bs.card ≤ k.choose s via colW k injectivity on aligned block
    have hWinj : Set.InjOn (colW k) (Bs : Set ℕ) := by
      intro u hu v hv heq
      have hmod : Nat.ModEq (2 ^ k) u v := mod_of_code_eq k u v heq
      have huB := hB u (Finset.mem_filter.mp hu).1
      have hvB := hB v (Finset.mem_filter.mp hv).1
      have hdu : u / 2 ^ k = q := Nat.div_eq_of_lt_le huB.1 huB.2
      have hdv : v / 2 ^ k = q := Nat.div_eq_of_lt_le hvB.1 hvB.2
      have eu := (Nat.div_add_mod u (2 ^ k)).symm
      have ev := (Nat.div_add_mod v (2 ^ k)).symm
      rw [hdu] at eu; rw [hdv] at ev
      change u % 2 ^ k = v % 2 ^ k at hmod
      omega
    have hsub : Bs.image (colW k) ⊆ (Finset.range k).powersetCard s := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨n, hn, rfl⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hn).2⟩
    calc Bs.card = (Bs.image (colW k)).card := (Finset.card_image_of_injOn hWinj).symm
      _ ≤ ((Finset.range k).powersetCard s).card := Finset.card_le_card hsub
      _ = k.choose s := by rw [Finset.card_powersetCard, Finset.card_range]
  · -- Bound 2: Bs.card ≤ 2 * 3 ^ s via colTn k injectivity into [3^s * q, 3^s * q + 2 * 3^s)
    have hTinj : Set.InjOn (colTn k) (Bs : Set ℕ) := hinj.mono (Finset.filter_subset _ _)
    have hsub : Bs.image (colTn k) ⊆ Finset.Ico (3 ^ s * q) (3 ^ s * q + 2 * 3 ^ s) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hnB, hcard⟩
      have hnb := hB n hnB
      let r := n - q * 2 ^ k
      have hrlt : r < 2 ^ k := by
        have : (q + 1) * 2 ^ k = q * 2 ^ k + 2 ^ k := by ring
        dsimp [r]; omega
      have hneq : n = r + 2 ^ k * q := by dsimp [r]; rw [mul_comm (2 ^ k) q]; omega
      have hsh := shift_aux_ew k r q
      rw [← hneq] at hsh
      have hW_r : (colW k r).card = s := by rw [← hsh.1, hcard]
      have hr2 : r < 2 ^ (k + 1) := by
        calc r < 2 ^ k := hrlt
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt : colTn k r < 2 * 3 ^ s := by
        have h := colTn_lt_two_pow3 k r hr2 k le_rfl
        simpa [Nat.sub_self, hW_r] using h
      rw [hsh.2, hW_r]
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    calc Bs.card = (Bs.image (colTn k)).card := (Finset.card_image_of_injOn hTinj).symm
      _ ≤ (Finset.Ico (3 ^ s * q) (3 ^ s * q + 2 * 3 ^ s)).card := Finset.card_le_card hsub
      _ = 2 * 3 ^ s := by rw [Nat.card_Ico]; omega

private lemma escape_window_core (k a : ℕ) (A : Finset ℕ)
    (hA : ∀ n ∈ A, a ≤ n ∧ n < a + 2 ^ k)
    (hinj : Set.InjOn (colTn k) (A : Set ℕ)) :
    A.card ≤ 2 * ∑ s ∈ Finset.range (k + 1), min (k.choose s) (2 * 3 ^ s) := by
  let q := a / 2 ^ k
  have hqa1 : q * 2 ^ k ≤ a := Nat.div_mul_le_self a (2 ^ k)
  have hqa2 : a < (q + 1) * 2 ^ k := by
    have hmod : a % 2 ^ k < 2 ^ k := Nat.mod_lt a (Nat.pow_pos (by decide))
    have hdiv := (Nat.div_add_mod a (2 ^ k)).symm
    have h1 : (q + 1) * 2 ^ k = 2 ^ k * q + 2 ^ k := by ring
    dsimp [q] at h1 ⊢
    omega
  let A1 := A.filter (fun n => n < (q + 1) * 2 ^ k)
  let A2 := A.filter (fun n => ¬ (n < (q + 1) * 2 ^ k))
  have hsplit : A.card = A1.card + A2.card := by
    have hunion : A1 ∪ A2 = A := by ext n; simp only [A1, A2, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro n h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have h1 : A1.card ≤ ∑ s ∈ Finset.range (k + 1), min (k.choose s) (2 * 3 ^ s) := by
    apply aligned_block_bound k q A1
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnA, hlt⟩
      exact ⟨le_trans hqa1 (hA n hnA).1, hlt⟩
    · exact hinj.mono (Finset.filter_subset _ _)
  have h2 : A2.card ≤ ∑ s ∈ Finset.range (k + 1), min (k.choose s) (2 * 3 ^ s) := by
    apply aligned_block_bound k (q + 1) A2
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnA, hge⟩
      have hnb := hA n hnA
      have hq2 : ((q + 1) + 1) * 2 ^ k = (q + 1) * 2 ^ k + 2 ^ k := by ring
      exact ⟨by omega, by omega⟩
    · exact hinj.mono (Finset.filter_subset _ _)
  omega

private lemma colTn_add_ew (a b x : ℕ) : colTn (a + b) x = colTn b (colTn a x) := by
  induction b with
  | zero => rfl
  | succ m ih =>
    change colT (colTn (a + m) x) = colT (colTn m (colTn a x))
    rw [ih]

theorem Conjectures.Collatz.EscapeSample : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let S : ℕ → ℕ := fun k => ∑ s ∈ Finset.range (k + 1), min (k.choose s) (2 * 3 ^ s); ∀ x k a : ℕ, ∀ I : Finset ℕ, (∀ i ∈ I, a ≤ Tn i x ∧ Tn i x < a + 2 ^ k) → Set.InjOn (fun i => Tn (i + k) x) (↑I : Set ℕ) → I.card ≤ 2 * S k)) := by
  classical
  dsimp only
  intro x k a I hI hinj
  let A : Finset ℕ := I.image (fun i => colTn i x)
  have hI_inj : Set.InjOn (fun i => colTn i x) (I : Set ℕ) := by
    intro i hi j hj heq
    apply hinj hi hj
    dsimp only at heq
    change colTn (i + k) x = colTn (j + k) x
    rw [colTn_add_ew, colTn_add_ew, heq]
  have hA_inj : Set.InjOn (colTn k) (A : Set ℕ) := by
    intro u hu v hv heq
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    have hij : i = j := hinj hi hj (by change colTn (i + k) x = colTn (j + k) x; rw [colTn_add_ew, colTn_add_ew, heq])
    rw [hij]
  have hA_bd : ∀ n ∈ A, a ≤ n ∧ n < a + 2 ^ k := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
    exact hI i hi
  have hcard : I.card = A.card := (Finset.card_image_of_injOn hI_inj).symm
  rw [hcard]
  exact escape_window_core k a A hA_bd hA_inj
