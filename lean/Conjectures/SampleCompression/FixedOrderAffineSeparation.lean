import Mathlib


namespace Fork

private theorem finiteRanks {I : Type} [Fintype I] {T : Type} [LinearOrder T] (d : I → T) :
    ∃ u : Fin (Fintype.card I) ≃ I, Monotone (d ∘ u) := by
  let v := (Fintype.equivFin I).symm
  exact ⟨(Tuple.sort (d ∘ v)).trans v, Tuple.monotone_sort (d ∘ v)⟩

private theorem coverAssignments {O B P : Type} [Fintype O] [Fintype B] [Fintype P]
    (h : Fintype.card O * (Fintype.card P - 1) ^ Fintype.card B <
      Fintype.card P ^ Fintype.card B) (f : O → B → P) :
    ∃ a : B → P, ∀ o : O, ∃ b, a b = f o b := by
  classical
  by_contra! hn
  let A := Σ o : O, (b : B) → {p : P // ¬ p = f o b}
  let g : A → B → P := fun z b => (z.2 b).val
  have hs : Function.Surjective g := by
    intro a
    obtain ⟨o, ho⟩ := hn a
    exact ⟨⟨o, fun b => ⟨a b, ho b⟩⟩, rfl⟩
  have hm := Fintype.card_le_of_surjective g hs
  have hx : ∀ y : P, Fintype.card {p : P // ¬ p = y} = Fintype.card P - 1 := by
    intro y
    rw [Fintype.card_subtype_compl (fun p => p = y), Fintype.card_subtype_eq]
  rw [Fintype.card_fun] at hm
  apply h.not_ge
  refine hm.trans_eq ?_
  unfold A
  rw [Fintype.card_sigma]
  simp only [Fintype.card_pi, hx, Finset.prod_const, Finset.card_univ, Finset.sum_const,
    smul_eq_mul]

private theorem chooseLabels {X B I : Type} [Fintype X] [Fintype B] [Fintype I] [DecidableEq I]
    (d : I → ℕ) (g : B → I → X) (hg : ∀ b, Function.Injective (g b))
    (h : Fintype.card X ^ Fintype.card X *
      (Fintype.card (Equiv.Perm I) - 1) ^ Fintype.card B <
      Fintype.card (Equiv.Perm I) ^ Fintype.card B) :
    ∃ a : B → Equiv.Perm I, ∀ ord : X → ℕ, Function.Injective ord →
      ∃ b, ∀ i j, d i < d j → ord (g b (a b i)) < ord (g b (a b j)) := by
  classical
  obtain ⟨u, hu⟩ := finiteRanks d
  have hf : ∀ (o : X → Fin (Fintype.card X)) (b : B), ∃ a : Equiv.Perm I,
      Function.Injective o → ∀ i j, d i < d j → o (g b (a i)) < o (g b (a j)) := by
    intro o b
    obtain ⟨v, hv⟩ := finiteRanks (o ∘ g b)
    refine ⟨u.symm.trans v, ?_⟩
    intro ho i j hij
    have hv' := hv.strictMono_of_injective ((ho.comp (hg b)).comp v.injective)
    apply hv' (a := u.symm i) (b := u.symm j)
    apply hu.reflect_lt
    simpa using hij
  choose f hf using hf
  obtain ⟨a, ha⟩ := coverAssignments (by rw [Fintype.card_fun, Fintype.card_fin]; exact h) f
  refine ⟨a, ?_⟩
  intro ord ho
  obtain ⟨w, hw⟩ := finiteRanks ord
  obtain ⟨b, hb⟩ := ha w.symm
  refine ⟨b, ?_⟩
  intro i j hij
  rw [hb]
  have ht := (hw.strictMono_of_injective (ho.comp w.injective))
    (hf w.symm b w.symm.injective i j hij)
  simpa using ht

private theorem orderSize (K L : ℕ) (hL : 0 < L) :
    ∃ n : ℕ, 1 + 2 * (K * n) < n * n ∧
      (K * n) ^ (K * n) * (L - 1) ^ (n * n) < L ^ (n * n) := by
  have hr : (↑(L-1 : ℕ) : ℝ) / L < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.sub_lt hL (by decide : 0 < 1)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one K (by positivity) hr).const_mul
    ((K : ℝ) ^ K)
  rw [mul_zero] at ht
  obtain ⟨n, hn, h⟩ := ((Filter.eventually_ge_atTop (2*K+2)).and
    (ht.eventually_lt_const zero_lt_one)).exists
  have hn0 : 0 < n := by omega
  refine ⟨n, ?_, ?_⟩
  · nlinarith [Nat.mul_le_mul_right n hn]
  · have hnat : (K * n) ^ K * (L-1) ^ n < L ^ n := by
      rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (by positivity),
        ← mul_assoc, ← mul_pow] at h
      exact_mod_cast h
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_lt_pow_left hnat hn0.ne'

private theorem lineCross (a b c d x y : ℕ) (hxy : x ≠ y)
    (hx : a + x*b = c + x*d) (hy : a + y*b = c + y*d) :
    a = c ∧ b = d := by
  have hx' : (a : ℤ) + x*(b : ℤ) = c + x*(d : ℤ) := by exact_mod_cast hx
  have hy' : (a : ℤ) + y*(b : ℤ) = c + y*(d : ℤ) := by exact_mod_cast hy
  have hz : ((x : ℤ) - y)*((b : ℤ) - d) = 0 := by
    linear_combination hx' - hy'
  have he : b = d := by
    have hne : (x : ℤ) - y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxy)
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne)
  subst d
  exact ⟨Nat.add_right_cancel hx, rfl⟩

theorem orders (I : Type) [Fintype I] [Nonempty I] (d : I → ℕ) :
    ∃ (X B : Type) (_ : Fintype X) (_ : Fintype B) (e : B → I → X),
      (∀ b, Function.Injective (e b)) ∧
      (∀ b c i j k l, i ≠ j → e b i = e c k → e b j = e c l → b = c) ∧
      (1 + 2 * Fintype.card X < Fintype.card B) ∧
      ∀ ord : X → ℕ, Function.Injective ord →
        ∃ b, ∀ i j, d i < d j → ord (e b i) < ord (e b j) := by
  classical
  let N := Fintype.card I
  obtain ⟨n, hn, hsize⟩ := orderSize (N * N) (Fintype.card (Equiv.Perm I)) Fintype.card_pos
  let B := Fin n × Fin n
  let X := I × Fin (N*n)
  let r : I ≃ Fin N := Fintype.equivFin I
  let g : B → I → X := fun b i => (i, ⟨b.1.val + (r i).val * b.2.val, by
    have h1 := b.1.isLt
    have h2 := Nat.mul_le_mul_left (r i).val b.2.isLt.le
    have h3 := Nat.mul_le_mul_right n (r i).isLt
    rw [Nat.succ_mul] at h3
    omega⟩)
  have hg : ∀ b, Function.Injective (g b) := fun b _ _ h => congrArg Prod.fst h
  have hX : Fintype.card X = N * N * n := by
    simp only [X, Fintype.card_prod, Fintype.card_fin, N, mul_assoc]
  have hB : Fintype.card B = n * n := by simp [B]
  obtain ⟨a, ha⟩ := chooseLabels d g hg (by rw [hX, hB]; exact hsize)
  refine ⟨X, B, inferInstance, inferInstance, fun b i => g b (a b i),
    fun b => (hg b).comp (a b).injective, ?_, by rw [hX, hB]; exact hn, ha⟩
  intro b c i j k l hij hik hjl
  dsimp only at hik hjl
  have hik' : a b i = a c k := congrArg Prod.fst hik
  have hjl' : a b j = a c l := congrArg Prod.fst hjl
  rw [← hik'] at hik
  rw [← hjl'] at hjl
  have hxy := Fin.val_ne_of_ne (r.injective.ne ((a b).injective.ne hij))
  have hh := lineCross b.1.val b.2.val c.1.val c.2.val _ _ hxy
    (congrArg (fun z : X => z.2.val) hik) (congrArg (fun z : X => z.2.val) hjl)
  exact Prod.ext (Fin.ext hh.1) (Fin.ext hh.2)

end Fork


namespace Fork

def dFamily {I X B : Type} (e : B → I → X) (v : I → ℕ) : Set (X → Bool) :=
  {h | (∀ x y, h x = true → h y = true → x = y) ∨
    ∃ b n, ∀ x, h x = true ↔ ∃ i, e b i = x ∧ v i ≤ n}

/-- The latest positive index together with any other positive uniquely forces all observed
positives. If there are fewer than two positives we can use the whole positive sample. -/
theorem dcompress {I X B : Type} [Fintype I]
    (e : B → I → X) (ei : ∀ b, Function.Injective (e b))
    (uniq : ∀ b c i j k l, i ≠ j → e b i = e c k → e b j = e c l → b = c)
    (v : I → ℕ) (P : Finset X) (h : X → Bool) (hh : h ∈ dFamily e v)
    (hp : ∀ x ∈ P, h x = true) :
    ∃ T ⊆ P, T.card ≤ 2 ∧ ∀ g ∈ dFamily e v, (∀ x ∈ T, g x = true) → ∀ x ∈ P, g x = true := by
  classical
  by_cases hc : P.card ≤ 1
  · exact ⟨P, Finset.Subset.refl P, hc.trans (by decide), fun _ _ a => a⟩
  have hc' : 1 < P.card := lt_of_not_ge hc
  rcases hh with small | ⟨b, n, hb⟩
  · exact (hc (Finset.card_le_one.mpr (fun x hx y hy => small x y (hp x hx) (hp y hy)))).elim
  let J := Finset.univ.filter fun i => e b i ∈ P
  have hj : ∀ x ∈ P, ∃ i ∈ J, e b i = x := by
    intro x hx
    obtain ⟨i, hi, _⟩ := (hb x).mp (hp x hx)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hx⟩, hi⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < P.card from Nat.zero_lt_one.trans hc')
  obtain ⟨i₀, hi₀, _⟩ := hj x hx
  obtain ⟨i, hi, hmax⟩ := J.exists_max_image v ⟨i₀, hi₀⟩
  have hai : e b i ∈ P := (Finset.mem_filter.mp hi).2
  obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne hc' (e b i)
  obtain ⟨j, _, rfl⟩ := hj y hy
  refine ⟨{e b j, e b i}, ?_, (Finset.card_pair hne).le, ?_⟩
  · exact Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hai)
  intro g hg hgt
  have gj := hgt (e b j) (by simp)
  have gi := hgt (e b i) (by simp)
  rcases hg with small | ⟨c, m, hu⟩
  · exact (hne (small _ _ gj gi)).elim
  obtain ⟨k, hk, _⟩ := (hu _).mp gj
  obtain ⟨l, hl, hvl⟩ := (hu _).mp gi
  have hbc := uniq b c j i k l (fun a => hne (congrArg (e b) a)) hk.symm hl.symm
  subst c
  have hli := ei b hl
  subst l
  intro z hz
  obtain ⟨r, hr, rfl⟩ := hj z hz
  exact (hu _).mpr ⟨r, rfl, (hmax r hr).trans hvl⟩

/-- Intersect the concepts compatible with all positive entries of the received message. -/
theorem dtable {I X B : Type} [Fintype I] [Fintype X]
    (e : B → I → X) (ei : ∀ b, Function.Injective (e b))
    (uniq : ∀ b c i j k l, i ≠ j → e b i = e c k → e b j = e c l → b = c)
    (v : I → ℕ) :
    ∃ D : Finset (X × Bool) → X → Bool,
      ∀ s : Finset (X × Bool), (∃ h ∈ dFamily e v, ∀ z ∈ s, h z.1 = z.2) →
      ∃ t ⊆ s, t.card = min s.card 2 ∧ ∀ z ∈ s, D t z.1 = z.2 := by
  classical
  let C := fun (t : Finset (X × Bool)) x =>
    ∀ g ∈ dFamily e v, (∀ y, (y, true) ∈ t → g y = true) → g x = true
  refine ⟨fun t x => decide (C t x), ?_⟩
  rintro s ⟨h, hh, hs⟩
  let P := Finset.univ.filter fun x => (x, true) ∈ s
  have hp : ∀ x ∈ P, h x = true := fun x hx => hs (x, true) (Finset.mem_filter.mp hx).2
  obtain ⟨T, hT, hc, hforce⟩ := dcompress e ei uniq v P h hh hp
  let M := T.image fun x => (x, true)
  have hM : M ⊆ s := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp (hT hx)).2
  have hmc : M.card ≤ min s.card 2 :=
    le_min (Finset.card_le_card hM) (Finset.card_image_le.trans hc)
  obtain ⟨t, ht, hts, htcard⟩ := Finset.exists_subsuperset_card_eq hM hmc (min_le_left _ _)
  refine ⟨t, hts, htcard, ?_⟩
  rintro ⟨x, (_ | _)⟩ hx
  · change decide (C t x) = false
    apply decide_eq_false
    intro hcx
    have htrue := hcx h hh (fun y hy => hs (y, true) (hts hy))
    have hfalse : h x = false := hs (x, false) hx
    exact Bool.noConfusion (htrue.symm.trans hfalse)
  · change decide (C t x) = true
    apply decide_eq_true
    intro g hg hgt
    apply hforce g hg _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    intro y hy
    exact hgt y (ht (Finset.mem_image.mpr ⟨y, hy, rfl⟩))

theorem dupper {I X B : Type} [Fintype I]
    (e : B → I → X) (ei : ∀ b, Function.Injective (e b))
    (uniq : ∀ b c i j k l, i ≠ j → e b i = e c k → e b j = e c l → b = c)
    (v : I → ℕ) :
    ∀ U : Finset X, (∀ f : X → Bool, ∃ h ∈ dFamily e v, ∀ x ∈ U, h x = f x) →
      U.card ≤ 2 := by
  classical
  intro U sh
  obtain ⟨h, hh, hs⟩ := sh (fun _ => true)
  obtain ⟨T, hT, hc, hforce⟩ := dcompress e ei uniq v U h hh hs
  obtain ⟨g, hg, hgt⟩ := sh (fun x => decide (x ∈ T))
  have hpos := hforce g hg (fun x hx => (hgt x (hT hx)).trans (decide_eq_true hx))
  have hut : U ⊆ T := by
    intro x hx
    exact of_decide_eq_true ((hgt x hx).symm.trans (hpos x hx))
  exact (Finset.card_le_card hut).trans hc

theorem decode {I X B : Type} [Fintype I] [Fintype X] [Fintype B]
    (e : B → I → X) (ei : ∀ b, Function.Injective (e b))
    (uniq : ∀ b c i j k l, i ≠ j → e b i = e c k → e b j = e c l → b = c)
    (hb : 1 + 2 * Fintype.card X < Fintype.card B)
    (hi : 2 ≤ Fintype.card I) (v : I → ℕ) :
    ∃ H : Set (X → Bool),
      (∀ b : B, ∀ n : ℕ, ∃ h ∈ H, ∀ i, (h (e b i) = true ↔ v i ≤ n)) ∧
      (∀ U : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ U, h x = f x) → U.card ≤ 2) ∧
      (∃ U : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ U, h x = f x) ∧ U.card = 2) ∧
      1 + 2 * Fintype.card X < H.ncard ∧
      ∃ D : Finset (X × Bool) → X → Bool,
      ∀ s : Finset (X × Bool), (∃ h ∈ H, ∀ z ∈ s, h z.1 = z.2) →
      ∃ t ⊆ s, t.card = min s.card 2 ∧ ∀ z ∈ s, D t z.1 = z.2 := by
  classical
  let pr := fun (b : B) (n : ℕ) (x : X) => decide (∃ i, e b i = x ∧ v i ≤ n)
  have hp : ∀ b n, pr b n ∈ dFamily e v :=
    fun b n => Or.inr ⟨b, n, fun x => decide_eq_true_iff⟩
  let m := Finset.univ.sup v
  let full := fun b => pr b m
  have hf : ∀ b i, full b (e b i) = true := by
    intro b i
    apply decide_eq_true
    exact ⟨i, rfl, Finset.le_sup (f := v) (Finset.mem_univ _)⟩
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hi
  refine ⟨dFamily e v, ?_, dupper e ei uniq v, ?_, ?_, dtable e ei uniq v⟩
  · intro b n
    refine ⟨pr b n, hp b n, ?_⟩
    intro r
    constructor
    · intro h
      obtain ⟨t, ht, hle⟩ := of_decide_eq_true h
      exact ei b ht ▸ hle
    · intro hle
      exact decide_eq_true ⟨r, rfl, hle⟩
  · obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by omega)
    let U : Finset X := {e b i, e b j}
    refine ⟨U, ?_, Finset.card_pair ((ei b).ne hij)⟩
    intro f
    by_cases both : f (e b i) = true ∧ f (e b j) = true
    · refine ⟨full b, hp b m, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact (hf b i).trans both.1.symm
      · rw [Finset.mem_singleton.mp h, hf, both.2]
    let g := fun x => if x ∈ U then f x else false
    refine ⟨g, Or.inl ?_, fun x hx => ite_eq_left hx⟩
    intro x y hx hy
    simp [g, U] at hx hy
    rcases hx with ⟨(rfl | rfl), hx⟩ <;> rcases hy with ⟨(rfl | rfl), hy⟩
    · rfl
    · exact (both ⟨hx, hy⟩).elim
    · exact (both ⟨hy, hx⟩).elim
    · rfl
  · have hinj : Function.Injective full := by
      intro b c hbc
      have hx : full c (e b i) = true := hbc ▸ hf b i
      have hy : full c (e b j) = true := hbc ▸ hf b j
      obtain ⟨k, hk, _⟩ := of_decide_eq_true hx
      obtain ⟨l, hl, _⟩ := of_decide_eq_true hy
      exact uniq b c i j k l hij hk.symm hl.symm
    have hc := Set.ncard_le_ncard_of_injOn (s := Set.univ) (t := dFamily e v)
      full (fun b _ => hp b m) hinj.injOn
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hc
    exact hb.trans_le hc

end Fork


namespace Fork

theorem scores {X : Type} [Fintype X] (H : Set (X → Bool))
    (hc : 1 + 2 * Fintype.card X < H.ncard) (D : Finset (X × Bool) → X → Bool)
    (hd : ∀ s : Finset (X × Bool), (∃ h ∈ H, ∀ z ∈ s, h z.1 = z.2) →
      ∃ t ⊆ s, t.card = min s.card 2 ∧ ∀ z ∈ s, D t z.1 = z.2) : by
  classical
  exact
    let k := 2
    let r := 2
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let realS := fun s : Y => ∃ h ∈ H, fit s h
    let score := fun (l : ℕ) (w : Y → F → ℝ) (s : Y) =>
      ∑ V ∈ s.powerset.filter (fun V => V.card ≤ l),
        ∑ h, if fit s h then w V h else 0
    let W := fun (l : ℕ) (w : Y → F → ℝ) =>
      (∀ V h, 0 ≤ w V h) ∧ (∀ V, ∑ h, w V h = 1) ∧
      ∀ s, realS s → (1:ℝ) ≤ score l w s
    let live := fun (U : Y) (h : F) => ∃ w, W k w ∧ 0 < w U h
    let legal := fun (t : Y) (g : F) => fit t g ∧
      ∃ U ⊆ t, U.card ≤ k ∧ ∃ h, live U h ∧
        ∀ x, (∀ b : Bool, (x,b) ∉ t) → g x = h x
    let solves := fun L : Y → F → Prop => ∃ D : Y → F,
      (∀ t, realS t → t.card = r → L t (D t)) ∧
      ∀ s, realS s → r+1 ≤ s.card → ∃ t ⊆ s, t.card = r ∧ fit s (D t)
    (¬∃ w, W 1 w) ∧ (∃ w, W 2 w) ∧ solves legal := by
  classical
  intro k r Y F fit realS score W live legal solves
  constructor
  · rintro ⟨w, hn, hw, hs⟩
    let M : Finset (Finset (X × Bool)) :=
      insert ∅ (Finset.univ.image fun z : X × Bool => ({z} : Finset (X × Bool)))
    have hm : M.card ≤ 1 + 2 * Fintype.card X := by
      apply (Finset.card_insert_le _ _).trans
      apply (Nat.add_le_add_right Finset.card_image_le 1).trans
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
      omega
    have sub (s : Finset (X × Bool)) :
        s.powerset.filter (fun V => V.card ≤ 1) ⊆ M := by
      intro V hV
      have h := (Finset.mem_filter.mp hV).2
      rcases Nat.eq_zero_or_pos V.card with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]
        exact Finset.mem_insert_self _ _
      · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (show V.card = 1 by omega)
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)
    have hper (h : X → Bool) (hh : h ∈ H) : (1:ℝ) ≤ ∑ V ∈ M, w V h := by
      let s := Finset.univ.image fun x : X => (x,h x)
      have hf : fit s h := by
        intro z hz
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
        rfl
      have hg : ∀ g, fit s g → g = h := by
        intro g hfg
        funext x
        exact hfg (x,h x) (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
      apply (hs s ⟨h, hh, hf⟩).trans
      unfold score
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := fun V => w V h)
        (sub s) fun V _ _ => hn V h)
      apply Finset.sum_le_sum
      intro V _
      rw [Finset.sum_eq_single h, ite_eq_left hf]
      · exact fun g _ hne => ite_eq_right (fun hfg => hne (hg _ hfg))
      · simp
    let T := (Set.toFinite H).toFinset
    have hin : (T.card : ℝ) ≤ M.card := calc
      (T.card : ℝ) = ∑ _ ∈ T, (1:ℝ) := by simp
      _ ≤ ∑ h ∈ T, ∑ V ∈ M, w V h :=
        Finset.sum_le_sum fun h hh => hper h (by simpa [T] using hh)
      _ = ∑ V ∈ M, ∑ h ∈ T, w V h := Finset.sum_comm
      _ ≤ ∑ V ∈ M, ∑ h, w V h := Finset.sum_le_sum fun V _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun h _ _ => hn V h
      _ = M.card := by simp [hw]
    have hle : T.card ≤ M.card := by exact_mod_cast hin
    rw [Set.ncard_eq_toFinset_card H] at hc
    exact (not_lt_of_ge (hle.trans hm)) hc
  · let w := fun (V : Finset (X × Bool)) (h : X → Bool) =>
      if h = D V then (1 : ℝ) else 0
    have hn : ∀ V h, 0 ≤ w V h := by
      intro V h
      unfold w
      split <;> norm_num
    have hw : W 2 w := by
      refine ⟨hn, ?_, ?_⟩
      · intro V
        simp [w]
      intro s hs
      obtain ⟨t, ht, hcard, hD⟩ := hd s hs
      have ht' : t ∈ s.powerset.filter (fun V => V.card ≤ 2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht, hcard ▸ min_le_right _ _⟩
      have hpos : ∀ (V : Y) (h : F), 0 ≤ (if fit s h then w V h else 0) := by
        intro V h
        split
        · exact hn _ _
        · exact le_rfl
      unfold score
      apply le_trans _ (Finset.single_le_sum
        (f := fun V => ∑ h, if fit s h then w V h else 0)
        (fun V _ => Finset.sum_nonneg fun h _ => hpos V h) ht')
      apply le_trans _ (Finset.single_le_sum (fun h _ => hpos t h)
        (Finset.mem_univ (D t)))
      have hfit : fit s (D t) := hD
      simp [hfit, w]
    refine ⟨⟨w, hw⟩, D, ?_, ?_⟩
    · intro s hs hsc
      obtain ⟨t, ht, hcard, hD⟩ := hd s hs
      change s.card = 2 at hsc
      rw [hsc, min_self] at hcard
      obtain rfl := Finset.eq_of_subset_of_card_le ht (hsc.le.trans hcard.ge)
      refine ⟨hD, t, Finset.Subset.refl _, hcard.le, D t, ⟨w, hw, ?_⟩, fun _ _ => rfl⟩
      simp [w]
    · intro s hs hsc
      obtain ⟨t, ht, hcard, hD⟩ := hd s hs
      change 2 + 1 ≤ s.card at hsc
      rw [min_eq_right (by omega : 2 ≤ s.card)] at hcard
      exact ⟨t, ht, hcard, hD⟩

end Fork


namespace Fork

abbrev Grid (q : ℕ) := Fin (q+1) × Fin (2^q+1)

/-- On an ordered block, each new point bisects the still feasible integer
    thresholds. Every previous label remains realized throughout that interval. -/
theorem failScan {q : ℕ} {X : Type} (ord : X → ℕ) (e : Grid q → X)
    (he : ∀ i j, i.1.val < j.1.val → ord (e i) < ord (e j))
    (H : Set (X → Bool))
    (ht : ∀ n : ℕ, ∃ h ∈ H, ∀ i, (h (e i) = true ↔ i.2.val ≤ n))
    (p : Finset (X × Bool) → X → Bool) :
    ∃ s : Finset (X × Bool), (∃ h ∈ H, ∀ z ∈ s, h z.1 = z.2) ∧ s.card = q ∧
      ∀ z ∈ s, p (s.filter (fun y => ord y.1 < ord z.1)) z.1 ≠ z.2 := by
  classical
  let Good := fun (s : Finset (X × Bool)) (a k : ℕ) =>
    ∀ z ∈ s, ∃ i : Grid q, z.1 = e i ∧ i.1.val < s.card ∧
      (z.2 = true → i.2.val ≤ a) ∧ (z.2 = false → a + 2^k ≤ i.2.val)
  let Fails := fun (s : Finset (X × Bool)) =>
    ∀ z ∈ s, p (s.filter (fun y => ord y.1 < ord z.1)) z.1 ≠ z.2
  suffices step : ∀ k (s : Finset (X × Bool)) a, s.card + k = q →
      a + 2^k ≤ 2^q → Good s a k → Fails s →
      ∃ t : Finset (X × Bool), (∃ h ∈ H, ∀ z ∈ t, h z.1 = z.2) ∧ t.card = q ∧
        Fails t by
    exact step q ∅ 0 (by simp) (by simp) (by simp [Good]) (by simp [Fails])
  intro k
  induction k with
  | zero =>
    intro s a hc _ hg hf
    obtain ⟨h, hh, hh'⟩ := ht a
    refine ⟨s, ⟨h, hh, ?_⟩, by simpa using hc, hf⟩
    intro z hz
    obtain ⟨i, hi, _, hpos, hneg⟩ := hg z hz
    rw [hi]
    cases hb : z.2 with
    | true => exact (hh' i).mpr (hpos hb)
    | false =>
      have hn := hneg hb
      simp only [pow_zero] at hn
      have hne : h (e i) ≠ true := mt (hh' i).mp (by omega)
      simpa using hne
  | succ k ih =>
    intro s a hc ha hg hf
    rw [pow_succ] at ha
    let i : Grid q := (⟨s.card, by omega⟩, ⟨a + 2^k, by omega⟩)
    let z : X × Bool := (e i, !(p s (e i)))
    have hlt : ∀ y ∈ s, ord y.1 < ord z.1 := by
      intro y hy
      obtain ⟨j, hj, hj', _⟩ := hg y hy
      rw [hj]
      exact he j i hj'
    have hn : z ∉ s := fun hz => lt_irrefl _ (hlt z hz)
    have hsz := Finset.card_insert_of_notMem hn
    let a' := if z.2 = true then a + 2^k else a
    have h1 : a ≤ a' := by unfold a'; split <;> omega
    have h2 : a' ≤ a + 2^k := by unfold a'; split <;> omega
    refine ih (insert z s) a' (by omega) (by omega) ?_ ?_
    · intro y hy
      rw [hsz]
      rcases Finset.mem_insert.mp hy with rfl | h
      · refine ⟨i, rfl, Nat.lt_succ_self _, ?_, ?_⟩
        · intro hz
          change a + 2^k ≤ a'
          simp [a', hz]
        · intro hz
          change a' + 2^k ≤ a + 2^k
          simp [a', hz]
      · obtain ⟨j, hj, hj', hp, hm⟩ := hg y h
        refine ⟨j, hj, by omega, fun ht => (hp ht).trans h1, ?_⟩
        intro ht
        have hu := hm ht
        rw [pow_succ] at hu
        omega
    · intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · subst y
        have hfilter : (insert z s).filter (fun y => ord y.1 < ord z.1) = s := by
          rw [Finset.filter_insert]
          simp [Finset.filter_eq_self.mpr hlt]
        rw [hfilter]
        change p s (e i) ≠ !(p s (e i))
        cases p s (e i) <;> decide
      · have hnlt := not_lt_of_ge (hlt y h).le
        simpa only [Finset.filter_insert, ite_eq_right hnlt] using hf y h

end Fork


theorem Conjectures.SampleCompression.FixedOrderAffineSeparation : (by
  classical
  exact ∀ q : ℕ, 0 < q →
    ∃ (X : Type) (_ : Fintype X) (H : Set (X → Bool)),
    let k := 2
    let r := 2
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let realS := fun s : Y => ∃ h ∈ H, fit s h
    let score := fun (l : ℕ) (w : Y → F → ℝ) (s : Y) =>
      ∑ V ∈ s.powerset.filter (fun V => V.card ≤ l),
        ∑ h, if fit s h then w V h else 0
    let W := fun (l : ℕ) (w : Y → F → ℝ) =>
      (∀ V h, 0 ≤ w V h) ∧ (∀ V, ∑ h, w V h = 1) ∧
      ∀ s, realS s → (1:ℝ) ≤ score l w s
    let live := fun (U : Y) (h : F) => ∃ w, W k w ∧ 0 < w U h
    let legal := fun (t : Y) (g : F) => fit t g ∧
      ∃ U ⊆ t, U.card ≤ k ∧ ∃ h, live U h ∧
        ∀ x, (∀ b : Bool, (x,b) ∉ t) → g x = h x
    let solves := fun L : Y → F → Prop => ∃ D : Y → F,
      (∀ t, realS t → t.card = r → L t (D t)) ∧
      ∀ s, realS s → r+1 ≤ s.card → ∃ t ⊆ s, t.card = r ∧ fit s (D t)
    let sh := fun U : Finset X => ∀ f : F, ∃ h ∈ H, ∀ x ∈ U, h x = f x
    (∀ U, sh U → U.card ≤ 2) ∧ (∃ U, sh U ∧ U.card = 2) ∧
    (¬∃ w, W 1 w) ∧ (∃ w, W 2 w) ∧ solves legal ∧
    ∀ ord : X → ℕ, Function.Injective ord → ∀ p : Y → F,
      ∃ s : Y, realS s ∧ s.card = q ∧
        ∀ z ∈ s, p (s.filter (fun y => ord y.1 < ord z.1)) z.1 ≠ z.2) := by
  classical
  intro q hq
  have hsize : 2 ≤ Fintype.card (Fork.Grid q) := by
    simp only [Fork.Grid, Fintype.card_prod, Fintype.card_fin]
    exact le_trans (by omega : 2 ≤ q + 1) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨X, B, fX, fB, e, ei, eu, hb, horder⟩ :=
    Fork.orders (Fork.Grid q) (fun i => i.1.val)
  obtain ⟨H, hthreshold, upper, lower, hcard, D, hd⟩ :=
    Fork.decode e ei eu hb hsize (fun i => i.2.val)
  obtain ⟨one, two, ok⟩ := Fork.scores H hcard D hd
  refine ⟨X, fX, H, upper, lower, one, two, ok, ?_⟩
  intro ord ho p
  obtain ⟨b, hb'⟩ := horder ord ho
  exact Fork.failScan ord (e b) hb' H (hthreshold b) p
