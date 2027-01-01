import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff Classical

abbrev GVert := ℤ × ℤ
abbrev DEdge := GVert × GVert

/-- Helper: check if a list of directed edges forms a closed directed cycle. -/
def IsDirCycle : List DEdge → Prop
  | [] => False
  | e :: es => (e :: es).IsChain (fun a b => a.2 = b.1) ∧
      ((e :: es).getLast (List.cons_ne_nil e es)).2 = e.1

private lemma isChain_of_suffix {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (hs : l₁ <:+ l₂) (hc : l₂.IsChain R) : l₁.IsChain R := by
  obtain ⟨pre, rfl⟩ := hs
  exact (List.isChain_append.1 hc).2.1

private lemma isChain_drop {α : Type*} {R : α → α → Prop} {l : List α} (n : ℕ)
    (hc : l.IsChain R) : (l.drop n).IsChain R :=
  isChain_of_suffix (List.drop_suffix n l) hc

private lemma isChain_take {α : Type*} {R : α → α → Prop} {l : List α} (n : ℕ)
    (hc : l.IsChain R) : (l.take n).IsChain R := by
  have h : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← h] at hc
  exact (List.isChain_append.1 hc).1

private lemma getLast_append_right {α : Type*} (l₁ l₂ : List α) (h₂ : l₂ ≠ []) :
    (l₁ ++ l₂).getLast (List.append_ne_nil_of_right_ne_nil l₁ h₂) = l₂.getLast h₂ := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append]
    rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil as h₂), ih]

private lemma trail_deg_diff (l : List DEdge) (hl : l ≠ []) (hnd : l.Nodup)
    (hch : l.IsChain (fun a b => a.2 = b.1)) (v : GVert) :
    (l.toFinset.filter fun e => e.1 = v).card + (if (l.getLast hl).2 = v then 1 else 0) =
    (l.toFinset.filter fun e => e.2 = v).card + (if (l.head hl).1 = v then 1 else 0) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a rest ih =>
    cases rest with
    | nil =>
      have h1 : (([a] : List DEdge).toFinset.filter fun e => e.1 = v).card = if a.1 = v then 1 else 0 := by
        rw [List.toFinset_cons, List.toFinset_nil, Finset.filter_insert, Finset.filter_empty]
        split_ifs <;> simp
      have h2 : (([a] : List DEdge).toFinset.filter fun e => e.2 = v).card = if a.2 = v then 1 else 0 := by
        rw [List.toFinset_cons, List.toFinset_nil, Finset.filter_insert, Finset.filter_empty]
        split_ifs <;> simp
      simp only [List.head_cons, List.getLast_singleton, h1, h2]
      by_cases ha1 : a.1 = v <;> by_cases ha2 : a.2 = v <;> simp [ha1, ha2]
    | cons b bs =>
      have ha_not : a ∉ b :: bs := (List.nodup_cons.1 hnd).1
      have hnd_r : (b :: bs).Nodup := (List.nodup_cons.1 hnd).2
      have hab : a.2 = b.1 := (List.isChain_cons_cons.1 hch).1
      have hch_r : (b :: bs).IsChain (fun x y => x.2 = y.1) := (List.isChain_cons_cons.1 hch).2
      have hrec := ih (List.cons_ne_nil b bs) hnd_r hch_r
      have hsp1 : ((a :: b :: bs).toFinset.filter fun e => e.1 = v).card =
          (if a.1 = v then 1 else 0) + ((b :: bs).toFinset.filter fun e => e.1 = v).card := by
        rw [List.toFinset_cons, Finset.filter_insert]
        split_ifs with hp
        · rw [Finset.card_insert_of_notMem (fun hm => ha_not (List.mem_toFinset.1 (Finset.mem_filter.1 hm).1))]; omega
        · omega
      have hsp2 : ((a :: b :: bs).toFinset.filter fun e => e.2 = v).card =
          (if a.2 = v then 1 else 0) + ((b :: bs).toFinset.filter fun e => e.2 = v).card := by
        rw [List.toFinset_cons, Finset.filter_insert]
        split_ifs with hp
        · rw [Finset.card_insert_of_notMem (fun hm => ha_not (List.mem_toFinset.1 (Finset.mem_filter.1 hm).1))]; omega
        · omega
      have hgl : (a :: b :: bs).getLast hl = (b :: bs).getLast (List.cons_ne_nil b bs) := rfl
      simp only [List.head_cons] at hrec ⊢
      rw [hgl, hsp1, hsp2, hab]
      by_cases h1 : a.1 = v <;> by_cases h2 : b.1 = v <;> simp [h1, h2] at hrec ⊢ <;> omega

private lemma extract_cycle_aux (E : Finset DEdge)
    (hbal : ∀ v : GVert, (E.filter fun e => e.1 = v).card = (E.filter fun e => e.2 = v).card)
    (hne : E.Nonempty) :
    ∃ γ : List DEdge, IsDirCycle γ ∧ γ.Nodup ∧ γ.toFinset ⊆ E := by
  obtain ⟨e0, he0⟩ := hne
  have hstep : ∀ (trail : List DEdge) (hne_t : trail ≠ []),
      trail.Nodup → trail.toFinset ⊆ E →
      trail.IsChain (fun a b => a.2 = b.1) →
      (trail.head hne_t).1 ≠ (trail.getLast hne_t).2 →
      ∃ e ∈ E, e ∉ trail ∧ e.1 = (trail.getLast hne_t).2 := by
    intro trail hne_t hnd hsub hch hopen
    set v := (trail.getLast hne_t).2
    have hin_sub : trail.toFinset.filter (fun e => e.2 = v) ⊆ E.filter (fun e => e.2 = v) :=
      Finset.filter_subset_filter _ hsub
    have hdd := trail_deg_diff trail hne_t hnd hch v
    have hlt_t : (trail.toFinset.filter fun e => e.1 = v).card <
        (trail.toFinset.filter fun e => e.2 = v).card := by
      have h1 : (trail.getLast hne_t).2 = v := rfl
      have h2 : (trail.head hne_t).1 ≠ v := hopen
      rw [ite_eq_left h1, ite_eq_right h2] at hdd
      omega
    have hlt_E : (trail.toFinset.filter fun e => e.1 = v).card < (E.filter fun e => e.1 = v).card := by
      have := Finset.card_le_card hin_sub
      rw [hbal v]; omega
    obtain ⟨e, he_in, he_out⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_E
    simp only [Finset.mem_filter] at he_in he_out
    refine ⟨e, he_in.1, fun hmem => he_out ⟨List.mem_toFinset.2 hmem, he_in.2⟩, he_in.2⟩
  have hbuild : ∀ k : ℕ, ∀ (trail : List DEdge) (hne_t : trail ≠ []),
      trail.Nodup → trail.toFinset ⊆ E →
      trail.IsChain (fun a b => a.2 = b.1) →
      E.card - trail.length ≤ k →
      ∃ γ : List DEdge, IsDirCycle γ ∧ γ.Nodup ∧ γ.toFinset ⊆ E := by
    intro k
    induction k with
    | zero =>
      intro trail hne_t hnd hsub hch hk
      by_cases hcl : (trail.head hne_t).1 = (trail.getLast hne_t).2
      · exact ⟨trail, by cases trail with | nil => exact absurd rfl hne_t | cons a as => exact ⟨hch, hcl.symm⟩, hnd, hsub⟩
      · obtain ⟨e, heE, henot, _⟩ := hstep trail hne_t hnd hsub hch hcl
        have hcard : (insert e trail.toFinset).card ≤ E.card :=
          Finset.card_le_card (Finset.insert_subset heE hsub)
        rw [Finset.card_insert_of_notMem (by simp [henot]), List.toFinset_card_of_nodup hnd] at hcard
        omega
    | succ k ih =>
      intro trail hne_t hnd hsub hch hk
      by_cases hcl : (trail.head hne_t).1 = (trail.getLast hne_t).2
      · exact ⟨trail, by cases trail with | nil => exact absurd rfl hne_t | cons a as => exact ⟨hch, hcl.symm⟩, hnd, hsub⟩
      · obtain ⟨e, heE, henot, he1⟩ := hstep trail hne_t hnd hsub hch hcl
        by_cases hhit : ∃ x ∈ trail, x.1 = e.2
        · have hsplit_fn : ∀ (l : List DEdge) (target : GVert), (∃ x ∈ l, x.1 = target) →
              ∃ (suf : List DEdge) (hsn : suf ≠ []), suf <:+ l ∧ (suf.head hsn).1 = target := by
            intro l target hex
            induction l with
            | nil => obtain ⟨x, hx, _⟩ := hex; simp at hx
            | cons a as ihs =>
              by_cases ha : a.1 = target
              · exact ⟨a :: as, List.cons_ne_nil a as, List.suffix_refl _, ha⟩
              · obtain ⟨x, hx, hxt⟩ := hex
                rcases List.mem_cons.1 hx with rfl | hxs
                · exact absurd hxt ha
                · obtain ⟨suf, hsn, hsuf, hsh⟩ := ihs ⟨x, hxs, hxt⟩
                  exact ⟨suf, hsn, hsuf.trans (List.suffix_cons a as), hsh⟩
          obtain ⟨suf, hsn, hsuf, hsh⟩ := hsplit_fn trail e.2 hhit
          have hch_s : suf.IsChain (fun a b => a.2 = b.1) := isChain_of_suffix hsuf hch
          have hgl_s : suf.getLast hsn = trail.getLast hne_t := by
            obtain ⟨pre, hpre⟩ := hsuf
            have h1 := getLast_append_right pre suf hsn
            simpa [hpre] using h1.symm
          set γ := suf ++ [e]
          have hγ_ne : γ ≠ [] := List.append_ne_nil_of_right_ne_nil suf (List.cons_ne_nil e [])
          have hγ_ch : γ.IsChain (fun a b => a.2 = b.1) := by
            rw [List.isChain_append]
            refine ⟨hch_s, List.isChain_singleton e, fun x hx y hy => ?_⟩
            simp only [Option.mem_def, List.getLast?_eq_some_getLast hsn, Option.some.injEq] at hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hx; subst hy; rw [hgl_s, he1]
          have hγ_cl : (γ.getLast hγ_ne).2 = (γ.head hγ_ne).1 := by
            have h1 : γ.getLast hγ_ne = e := getLast_append_right suf [e] (List.cons_ne_nil e [])
            have h2 : γ.head hγ_ne = suf.head hsn := List.head_append_of_ne_nil hsn
            rw [h1, h2, hsh]
          have hγ_nd : γ.Nodup :=
            List.nodup_append.2 ⟨hsuf.sublist.nodup hnd, List.nodup_singleton e, fun x hx y hy hxy => by
              simp only [List.mem_singleton] at hy; subst hy; subst hxy
              exact henot (hsuf.subset hx)⟩
          have hγ_sub : γ.toFinset ⊆ E := fun x hx => by
            rw [List.mem_toFinset] at hx
            rcases List.mem_append.1 hx with hxs | hxe
            · exact hsub (List.mem_toFinset.2 (hsuf.subset hxs))
            · simp only [List.mem_singleton] at hxe; subst hxe; exact heE
          refine ⟨γ, ?_, hγ_nd, hγ_sub⟩
          cases hγeq : γ with
          | nil => exact absurd hγeq hγ_ne
          | cons a as =>
            simp only [hγeq] at hγ_ch hγ_cl
            exact ⟨hγ_ch, hγ_cl⟩
        · set trail' := trail ++ [e]
          have ht'_ne : trail' ≠ [] := List.append_ne_nil_of_right_ne_nil trail (List.cons_ne_nil e [])
          have ht'_nd : trail'.Nodup :=
            List.nodup_append.2 ⟨hnd, List.nodup_singleton e, fun x hx y hy hxy => by
              simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact henot hx⟩
          have ht'_sub : trail'.toFinset ⊆ E := fun x hx => by
            rw [List.mem_toFinset] at hx
            rcases List.mem_append.1 hx with hxt | hxe
            · exact hsub (List.mem_toFinset.2 hxt)
            · simp only [List.mem_singleton] at hxe; subst hxe; exact heE
          have ht'_ch : trail'.IsChain (fun a b => a.2 = b.1) := by
            rw [List.isChain_append]
            refine ⟨hch, List.isChain_singleton e, fun x hx y hy => ?_⟩
            simp only [Option.mem_def, List.getLast?_eq_some_getLast hne_t, Option.some.injEq] at hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hx; subst hy; exact he1.symm
          have hlen_lt : trail'.length ≤ E.card := by
            have := Finset.card_le_card ht'_sub
            rwa [List.toFinset_card_of_nodup ht'_nd] at this
          exact ih trail' ht'_ne ht'_nd ht'_sub ht'_ch (by simp only [trail', List.length_append, List.length_singleton] at hlen_lt ⊢; omega)
  exact hbuild E.card [e0] (List.cons_ne_nil e0 []) (List.nodup_singleton e0)
    (by simp [he0]) (List.isChain_singleton e0) (by omega)

/-- Decompose any balanced finite set of directed edges into edge-disjoint simple directed cycles. -/
theorem cycle_decomp (E : Finset DEdge)
    (hbal : ∀ v : GVert, (E.filter fun e => e.1 = v).card = (E.filter fun e => e.2 = v).card) :
    ∃ cycles : List (List DEdge),
      (∀ γ ∈ cycles, IsDirCycle γ ∧ γ.Nodup) ∧
      cycles.flatten.Nodup ∧
      cycles.flatten.toFinset = E := by
  have haux : ∀ n : ℕ, ∀ F : Finset DEdge, F.card ≤ n →
      (∀ v : GVert, (F.filter fun e => e.1 = v).card = (F.filter fun e => e.2 = v).card) →
      ∃ cycles : List (List DEdge),
        (∀ γ ∈ cycles, IsDirCycle γ ∧ γ.Nodup) ∧
        cycles.flatten.Nodup ∧
        cycles.flatten.toFinset = F := by
    intro n
    induction n with
    | zero =>
      intro F hFc _
      have hFe : F = ∅ := Finset.card_eq_zero.1 (by omega)
      subst hFe; exact ⟨[], by simp, by simp, by simp⟩
    | succ n ih =>
      intro F hFc hFb
      by_cases hne : F.Nonempty
      · obtain ⟨γ, hcyc, hnd, hsub⟩ := extract_cycle_aux F hFb hne
        have hγ_ne : γ ≠ [] := by intro h; subst h; exact hcyc
        have hγ_bal : ∀ v : GVert,
            (γ.toFinset.filter fun e => e.1 = v).card = (γ.toFinset.filter fun e => e.2 = v).card := fun v => by
          cases hγeq : γ with
          | nil => exact absurd hγeq hγ_ne
          | cons a as =>
            rw [hγeq] at hcyc hnd
            have hdd := trail_deg_diff (a :: as) (List.cons_ne_nil a as) hnd hcyc.1 v
            rw [hcyc.2, List.head_cons] at hdd
            omega
        set F' := F \ γ.toFinset
        have hF'_card : F'.card ≤ n := by
          have hp : 0 < γ.toFinset.card := Finset.card_pos.2 (by
            cases γ with | nil => exact absurd rfl hγ_ne | cons a as => exact ⟨a, by simp⟩)
          have hsum := Finset.card_sdiff_add_card_eq_card hsub
          have hfeq : F'.card = (F \ γ.toFinset).card := rfl
          omega
        have hF'_bal : ∀ v : GVert,
            (F'.filter fun e => e.1 = v).card = (F'.filter fun e => e.2 = v).card := fun v => by
          have hsplit : ∀ p : DEdge → Prop, [DecidablePred p] →
              (F'.filter p).card + (γ.toFinset.filter p).card = (F.filter p).card := fun p _ => by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun e h1 h2 =>
              (Finset.mem_sdiff.1 (Finset.mem_filter.1 h1).1).2 (Finset.mem_filter.1 h2).1),
              ← Finset.filter_union, Finset.sdiff_union_of_subset hsub]
          have h1 := hsplit (fun e => e.1 = v)
          have h2 := hsplit (fun e => e.2 = v)
          have hb1 := hFb v; have hb2 := hγ_bal v
          omega
        obtain ⟨cs, hcs, hflat_nd, hflat_eq⟩ := ih F' hF'_card hF'_bal
        refine ⟨γ :: cs, ?_, ?_, ?_⟩
        · intro c hc; rcases List.mem_cons.1 hc with rfl | hcm
          · exact ⟨hcyc, hnd⟩
          · exact hcs c hcm
        · rw [List.flatten_cons, List.nodup_append]
          refine ⟨hnd, hflat_nd, fun x hx y hy hxy => ?_⟩
          subst hxy
          have hm : x ∈ F' := hflat_eq ▸ List.mem_toFinset.2 hy
          exact (Finset.mem_sdiff.1 hm).2 (List.mem_toFinset.2 hx)
        · rw [List.flatten_cons, List.toFinset_append, hflat_eq]
          ext x; simp only [Finset.mem_union, List.mem_toFinset]
          exact ⟨fun h => h.elim (fun hx => hsub (List.mem_toFinset.2 hx)) (fun hx => (Finset.mem_sdiff.1 hx).1),
            fun hx => by
              by_cases hm : x ∈ γ
              · exact Or.inl hm
              · exact Or.inr (Finset.mem_sdiff.2 ⟨hx, by simpa using hm⟩)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
        exact ⟨[], by simp, by simp, by simp⟩
  exact haux E.card E le_rfl hbal

/-- 1D FTC on the intersection of (x₀, x₁) with (-s, s) when g vanishes at ±s. -/
private lemma integral_Ioo_inter_symm_ftc {x₀ x₁ s : ℝ} (hx : x₀ ≤ x₁) (hs : 0 < s)
    {g g' : ℝ → ℝ} (hg_c : ContinuousOn g (Icc (-s) s)) (hg'_c : ContinuousOn g' (Icc (-s) s))
    (hhd : ∀ x ∈ Ioo (-s) s, HasDerivAt g (g' x) x)
    (hlo : g (-s) = 0) (hhi : g s = 0) :
    let ge : ℝ → ℝ := fun x => if |x| ≤ s then g x else 0
    ∫ x in Ioo x₀ x₁, (if x ∈ Ioo (-s) s then g' x else 0) = ge x₁ - ge x₀ := by
  intro ge
  have hge_of_le : ∀ x : ℝ, x ≤ -s → ge x = 0 := fun x hx' => by
    dsimp only [ge]; split_ifs with h
    · have : x = -s := by linarith [(abs_le.1 h).1]
      rw [this, hlo]
    · rfl
  have hge_of_ge : ∀ x : ℝ, s ≤ x → ge x = 0 := fun x hx' => by
    dsimp only [ge]; split_ifs with h
    · have : x = s := by linarith [(abs_le.1 h).2]
      rw [this, hhi]
    · rfl
  by_cases hxeq : x₀ = x₁
  · subst hxeq; simp
  have hx_lt : x₀ < x₁ := lt_of_le_of_ne hx hxeq
  set a := max x₀ (-s)
  set b := min x₁ s
  by_cases hab : a < b
  · have hcut : ∫ x in Ioo x₀ x₁, (if x ∈ Ioo (-s) s then g' x else 0) = ∫ x in a..b, g' x := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
          ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1; funext x
      by_cases h1 : x ∈ Ioo a b
      · have h2 : x ∈ Ioo x₀ x₁ := ⟨lt_of_le_of_lt (le_max_left _ _) h1.1, lt_of_lt_of_le h1.2 (min_le_left _ _)⟩
        have h3 : x ∈ Ioo (-s) s := ⟨lt_of_le_of_lt (le_max_right _ _) h1.1, lt_of_lt_of_le h1.2 (min_le_right _ _)⟩
        rw [indicator_of_mem h2, indicator_of_mem h1, ite_eq_left h3]
      · rw [indicator_of_notMem h1]
        by_cases h2 : x ∈ Ioo x₀ x₁
        · rw [indicator_of_mem h2, ite_eq_right fun h3 => h1 ⟨max_lt h2.1 h3.1, lt_min h2.2 h3.2⟩]
        · rw [indicator_of_notMem h2]
    have hsub : Icc a b ⊆ Icc (-s) s := fun x hx' => ⟨(le_max_right _ _).trans hx'.1, hx'.2.trans (min_le_right _ _)⟩
    have hsub_oo : Ioo a b ⊆ Ioo (-s) s := fun x hx' => ⟨lt_of_le_of_lt (le_max_right _ _) hx'.1, lt_of_lt_of_le hx'.2 (min_le_right _ _)⟩
    rw [hcut, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (hg_c.mono hsub)
          (fun x hx' => hhd x (hsub_oo hx')) ((hg'_c.mono hsub).intervalIntegrable_of_Icc hab.le)]
    have ha_eq : g a = ge x₀ := by
      by_cases h : x₀ ≤ -s
      · rw [show a = -s from max_eq_right h, hlo, hge_of_le x₀ h]
      · push Not at h
        have h1 : x₀ < s := lt_of_le_of_lt (le_max_left x₀ (-s)) (lt_of_lt_of_le hab (min_le_right x₁ s))
        rw [show a = x₀ from max_eq_left h.le]
        dsimp only [ge]; rw [ite_eq_left (abs_le.2 ⟨h.le, h1.le⟩)]
    have hb_eq : g b = ge x₁ := by
      by_cases h : s ≤ x₁
      · rw [show b = s from min_eq_right h, hhi, hge_of_ge x₁ h]
      · push Not at h
        have h1 : -s < x₁ := lt_of_le_of_lt (le_max_right x₀ (-s)) (lt_of_lt_of_le hab (min_le_left x₁ s))
        rw [show b = x₁ from min_eq_left h.le]
        dsimp only [ge]; rw [ite_eq_left (abs_le.2 ⟨h1.le, h.le⟩)]
    rw [ha_eq, hb_eq]
  · push Not at hab
    have h0 : ∀ x ∈ Ioo x₀ x₁, (if x ∈ Ioo (-s) s then g' x else 0) = 0 := fun x hx' =>
      ite_eq_right fun h3 => by linarith [lt_trans (max_lt hx'.1 h3.1) (lt_min hx'.2 h3.2)]
    rw [setIntegral_congr_fun measurableSet_Ioo h0, integral_zero]
    have hor : x₁ ≤ -s ∨ s ≤ x₀ := by
      by_contra hnot; push Not at hnot
      have : max x₀ (-s) < min x₁ s :=
        max_lt (lt_min hx_lt hnot.2) (lt_min hnot.1 (by linarith))
      linarith
    rcases hor with h1 | h2
    · rw [hge_of_le x₁ h1, hge_of_le x₀ (hx.trans h1), sub_self]
    · rw [hge_of_ge x₁ (h2.trans hx), hge_of_ge x₀ h2, sub_self]

/-- Continuity of the zero-extension of (F - c) * q outside closedBall 0 r when F = c on sphere 0 r. -/
lemma cont_ext_ball {r c : ℝ} {F q : ℂ → ℝ} (_hr : 0 < r)
    (hF : ContinuousOn F (closedBall (0 : ℂ) r)) (hq : ContinuousOn q (closedBall (0 : ℂ) r))
    (hF_bd : ∀ z : ℂ, ‖z‖ = r → F z = c) :
    Continuous (fun z : ℂ => (if ‖z‖ ≤ r then F z - c else 0) * (if ‖z‖ ≤ r then q z else 0)) := by
  set G : ℂ → ℝ := fun z => (if ‖z‖ ≤ r then F z - c else 0) * (if ‖z‖ ≤ r then q z else 0)
  have h_in : ContinuousOn G (closedBall (0 : ℂ) r) :=
    ((hF.sub (continuousOn_const (c := c))).mul hq).congr fun w hw => by
      have hw' : ‖w‖ ≤ r := by simpa [mem_closedBall_zero_iff] using hw
      change (if ‖w‖ ≤ r then F w - c else 0) * (if ‖w‖ ≤ r then q w else 0) = (F w - c) * q w
      rw [ite_eq_left hw', ite_eq_left hw']
  have h_out : ContinuousOn G (ball (0 : ℂ) r)ᶜ :=
    continuousOn_const.congr fun w hw => by
      have hge : r ≤ ‖w‖ := by simpa [mem_compl_iff, mem_ball_zero_iff, not_lt] using hw
      dsimp only [G]; split_ifs with hle
      · rw [hF_bd w (le_antisymm hle hge), sub_self, zero_mul]
      · simp
  exact continuousOn_univ.1 (by
    rw [show (univ : Set ℂ) = closedBall (0 : ℂ) r ∪ (ball (0 : ℂ) r)ᶜ by
      ext u; simp only [mem_univ, mem_union, mem_closedBall_zero_iff, mem_compl_iff, mem_ball_zero_iff,
        not_lt, true_iff]; exact le_total ‖u‖ r]
    exact h_in.union_of_isClosed h_out isClosed_closedBall isOpen_ball.isClosed_compl)

/-- Helper: C^1 regularity and continuity of dx/dy/dxy/dyx for C^2 φ on ball 0 r. -/
private lemma c2_partials_contOn {r : ℝ} (hr1 : r < 1) {φ : ℂ → ℝ} (hφ : ContDiffOn ℝ 2 φ unitDisk) :
    ContinuousOn (dx φ) (closedBall (0 : ℂ) r) ∧
    ContinuousOn (dy φ) (closedBall (0 : ℂ) r) ∧
    ContinuousOn (dx (dy φ)) (closedBall (0 : ℂ) r) ∧
    ContinuousOn (dy (dx φ)) (closedBall (0 : ℂ) r) ∧
    (∀ w ∈ ball (0 : ℂ) r, dx (dy φ) w = dy (dx φ) w) := by
  have hcb_sub : closedBall (0 : ℂ) r ⊆ unitDisk := fun w hw => by
    rw [unitDisk, mem_ball_zero_iff]; exact lt_of_le_of_lt (by simpa [mem_closedBall_zero_iff] using hw) hr1
  have hd_xy : ∀ w ∈ unitDisk,
      dx (dy φ) w = fderiv ℝ (fderiv ℝ φ) w 1 Complex.I ∧
      dy (dx φ) w = fderiv ℝ (fderiv ℝ φ) w Complex.I 1 := fun w hw => by
    have hcd := hφ.contDiffAt (unitDisk_isOpen.mem_nhds hw)
    have hdf : DifferentiableAt ℝ (fderiv ℝ φ) w := (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have heqy : dy φ =ᶠ[𝓝 w] fun u => (fderiv ℝ φ u) Complex.I :=
      Filter.eventually_of_mem (hcd.eventually (by norm_num)) fun u hu =>
        dy_eq_fderiv ((show ContDiffAt ℝ 2 φ u from hu).differentiableAt (by norm_num))
    have heqx : dx φ =ᶠ[𝓝 w] fun u => (fderiv ℝ φ u) 1 :=
      Filter.eventually_of_mem (hcd.eventually (by norm_num)) fun u hu =>
        dx_eq_fderiv ((show ContDiffAt ℝ 2 φ u from hu).differentiableAt (by norm_num))
    have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add w
    have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
      simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add w
    constructor
    · have heq1 : (fun t : ℝ => dy φ (w + (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => fderiv ℝ φ (w + (t : ℂ)) Complex.I := htx.eventually heqy
      change deriv (fun t : ℝ => dy φ (w + (t : ℂ))) 0 = _
      rw [heq1.deriv_eq]
      have hlin1 : HasDerivAt (fun t : ℝ => w + (t : ℂ)) (1 : ℂ) (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add w
      have hstep : HasFDerivAt (fun u : ℂ => fderiv ℝ φ u Complex.I)
          ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp (fderiv ℝ (fderiv ℝ φ) w)) w :=
        (ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp w hdf.hasFDerivAt
      have hstep' : HasFDerivAt (fun u : ℂ => fderiv ℝ φ u Complex.I)
          ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp (fderiv ℝ (fderiv ℝ φ) w)) (w + ((0 : ℝ) : ℂ)) := by
        simpa using hstep
      exact (hstep'.comp_hasDerivAt (0 : ℝ) hlin1).deriv
    · have heq2 : (fun t : ℝ => dx φ (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => fderiv ℝ φ (w + Complex.I * (t : ℂ)) 1 := hty.eventually heqx
      change deriv (fun t : ℝ => dx φ (w + Complex.I * (t : ℂ))) 0 = _
      rw [heq2.deriv_eq]
      have hlin2 : HasDerivAt (fun t : ℝ => w + Complex.I * (t : ℂ)) Complex.I (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add w
      have hstep : HasFDerivAt (fun u : ℂ => fderiv ℝ φ u 1)
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ φ) w)) w :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp w hdf.hasFDerivAt
      have hstep' : HasFDerivAt (fun u : ℂ => fderiv ℝ φ u 1)
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ φ) w)) (w + Complex.I * ((0 : ℝ) : ℂ)) := by
        simpa using hstep
      exact (hstep'.comp_hasDerivAt (0 : ℝ) hlin2).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hcd := hφ.contDiffAt (unitDisk_isOpen.mem_nhds (hcb_sub hw))
    have hev : dx φ =ᶠ[𝓝 w] fun u => (fderiv ℝ φ u) 1 :=
      Filter.eventually_of_mem (hcd.eventually (by norm_num)) fun u hu =>
        dx_eq_fderiv ((show ContDiffAt ℝ 2 φ u from hu).differentiableAt (by norm_num))
    exact (((hcd.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const).congr hev.symm).continuousWithinAt
  · intro w hw
    have hcd := hφ.contDiffAt (unitDisk_isOpen.mem_nhds (hcb_sub hw))
    have hev : dy φ =ᶠ[𝓝 w] fun u => (fderiv ℝ φ u) Complex.I :=
      Filter.eventually_of_mem (hcd.eventually (by norm_num)) fun u hu =>
        dy_eq_fderiv ((show ContDiffAt ℝ 2 φ u from hu).differentiableAt (by norm_num))
    exact (((hcd.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const).congr hev.symm).continuousWithinAt
  · intro w hw
    have hcd := hφ.contDiffAt (unitDisk_isOpen.mem_nhds (hcb_sub hw))
    have h2c : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) w :=
      ((hcd.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    have hev : dx (dy φ) =ᶠ[𝓝 w] fun u => fderiv ℝ (fderiv ℝ φ) u 1 Complex.I :=
      Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds (hcb_sub hw)) fun u hu => (hd_xy u hu).1
    exact (((h2c.clm_apply continuousAt_const).clm_apply continuousAt_const).congr hev.symm).continuousWithinAt
  · intro w hw
    have hcd := hφ.contDiffAt (unitDisk_isOpen.mem_nhds (hcb_sub hw))
    have h2c : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) w :=
      ((hcd.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    have hev : dy (dx φ) =ᶠ[𝓝 w] fun u => fderiv ℝ (fderiv ℝ φ) u Complex.I 1 :=
      Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds (hcb_sub hw)) fun u hu => (hd_xy u hu).2
    exact (((h2c.clm_apply continuousAt_const).clm_apply continuousAt_const).congr hev.symm).continuousWithinAt
  · intro w hw
    have hwD := hcb_sub (ball_subset_closedBall hw)
    have ⟨h1, h2⟩ := hd_xy w hwD
    rw [h1, h2, ((hφ.contDiffAt (unitDisk_isOpen.mem_nhds hwD)).isSymmSndFDerivAt (by simp)).eq 1 Complex.I]

private lemma diff_dy_of_c2 {φ : ℂ → ℝ} {w : ℂ} (hcd : ContDiffAt ℝ 2 φ w) :
    DifferentiableAt ℝ (dy φ) w := by
  have hev : dy φ =ᶠ[𝓝 w] fun u => fderiv ℝ φ u Complex.I :=
    Filter.eventually_of_mem (hcd.eventually (by norm_num)) fun u hu =>
      dy_eq_fderiv ((show ContDiffAt ℝ 2 φ u from hu).differentiableAt (by norm_num))
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) w :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).differentiableAt.comp w hdf).congr_of_eventuallyEq hev

private lemma diff_dx_of_c2 {φ : ℂ → ℝ} {w : ℂ} (hcd : ContDiffAt ℝ 2 φ w) :
    DifferentiableAt ℝ (dx φ) w := by
  have hev : dx φ =ᶠ[𝓝 w] fun u => fderiv ℝ φ u 1 :=
    Filter.eventually_of_mem (hcd.eventually (by norm_num)) fun u hu =>
      dx_eq_fderiv ((show ContDiffAt ℝ 2 φ u from hu).differentiableAt (by norm_num))
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) w :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).differentiableAt.comp w hdf).congr_of_eventuallyEq hev

private lemma rect_green_ball_deriv_x {F φ : ℂ → ℝ} {c x y : ℝ}
    (hmem : (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk)
    (hF : ContDiffOn ℝ 1 F unitDisk) (hφ : ContDiffOn ℝ 2 φ unitDisk) :
    HasDerivAt (fun u : ℝ => (F ((u : ℂ) + (y : ℂ) * Complex.I) - c) * dy φ ((u : ℂ) + (y : ℂ) * Complex.I))
      (dx F ((x : ℂ) + (y : ℂ) * Complex.I) * dy φ ((x : ℂ) + (y : ℂ) * Complex.I) +
       (F ((x : ℂ) + (y : ℂ) * Complex.I) - c) * dx (dy φ) ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
  set w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hFd : DifferentiableAt ℝ F w := (hF.contDiffAt (unitDisk_isOpen.mem_nhds hmem)).differentiableAt (by norm_num)
  have hdyd : DifferentiableAt ℝ (dy φ) w := diff_dy_of_c2 (hφ.contDiffAt (unitDisk_isOpen.mem_nhds hmem))
  have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I) (1 : ℂ) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).add_const ((y : ℂ) * Complex.I)
  have h1 : HasDerivAt (fun u : ℝ => F ((u : ℂ) + (y : ℂ) * Complex.I) - c) (dx F w) x := by
    have h0 := hFd.hasFDerivAt.comp_hasDerivAt x hlin
    exact (h0.congr_deriv (dx_eq_fderiv hFd).symm).sub_const c
  have h2 : HasDerivAt (fun u : ℝ => dy φ ((u : ℂ) + (y : ℂ) * Complex.I)) (dx (dy φ) w) x := by
    have h0 := hdyd.hasFDerivAt.comp_hasDerivAt x hlin
    exact h0.congr_deriv (dx_eq_fderiv hdyd).symm
  exact (h1.mul h2).congr_deriv (by ring)

private lemma rect_green_ball_deriv_y {F φ : ℂ → ℝ} {c x y : ℝ}
    (hmem : (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk)
    (hF : ContDiffOn ℝ 1 F unitDisk) (hφ : ContDiffOn ℝ 2 φ unitDisk) :
    HasDerivAt (fun u : ℝ => (F ((x : ℂ) + (u : ℂ) * Complex.I) - c) * dx φ ((x : ℂ) + (u : ℂ) * Complex.I))
      (dy F ((x : ℂ) + (y : ℂ) * Complex.I) * dx φ ((x : ℂ) + (y : ℂ) * Complex.I) +
       (F ((x : ℂ) + (y : ℂ) * Complex.I) - c) * dy (dx φ) ((x : ℂ) + (y : ℂ) * Complex.I)) y := by
  set w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hFd : DifferentiableAt ℝ F w := (hF.contDiffAt (unitDisk_isOpen.mem_nhds hmem)).differentiableAt (by norm_num)
  have hdxd : DifferentiableAt ℝ (dx φ) w := diff_dx_of_c2 (hφ.contDiffAt (unitDisk_isOpen.mem_nhds hmem))
  have hlin : HasDerivAt (fun u : ℝ => (x : ℂ) + (u : ℂ) * Complex.I) Complex.I y := by
    have h0 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).mul_const Complex.I).const_add (x : ℂ)
    exact h0.congr_deriv (by simp)
  have h1 : HasDerivAt (fun u : ℝ => F ((x : ℂ) + (u : ℂ) * Complex.I) - c) (dy F w) y := by
    have h0 := hFd.hasFDerivAt.comp_hasDerivAt y hlin
    exact (h0.congr_deriv (dy_eq_fderiv hFd).symm).sub_const c
  have h2 : HasDerivAt (fun u : ℝ => dx φ ((x : ℂ) + (u : ℂ) * Complex.I)) (dy (dx φ) w) y := by
    have h0 := hdxd.hasFDerivAt.comp_hasDerivAt y hlin
    exact h0.congr_deriv (dy_eq_fderiv hdxd).symm
  exact (h1.mul h2).congr_deriv (by ring)

private lemma rect_green_ball_I1 {x₀ x₁ y₀ y₁ r c : ℝ} (hx : x₀ ≤ x₁) (hr : 0 < r) (hr1 : r < 1)
    {F φ : ℂ → ℝ} (hF : ContDiffOn ℝ 1 F unitDisk) (hφ : ContDiffOn ℝ 2 φ unitDisk)
    (hF_bd : ∀ z : ℂ, ‖z‖ = r → F z = c)
    (hcb_sub : closedBall (0 : ℂ) r ⊆ unitDisk)
    (hdx_F_c : ContinuousOn (dx F) (closedBall (0 : ℂ) r))
    (hdy_φ_c : ContinuousOn (dy φ) (closedBall (0 : ℂ) r))
    (hdxy_c : ContinuousOn (dx (dy φ)) (closedBall (0 : ℂ) r))
    (hi1 : IntegrableOn (fun z : ℝ × ℝ =>
      if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r then
        dx F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dy φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) +
        (F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - c) * dx (dy φ) ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
      else 0) (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁) volume) :
    let Fe : ℂ → ℝ := fun z => if ‖z‖ ≤ r then F z - c else 0
    let dyφe : ℂ → ℝ := fun z => if ‖z‖ ≤ r then dy φ z else 0
    ∫ z in Ioo x₀ x₁ ×ˢ Ioo y₀ y₁,
      (if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r then
        dx F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dy φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) +
        (F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - c) * dx (dy φ) ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
       else 0) =
      (∫ y in Ioo y₀ y₁, Fe ((x₁ : ℂ) + (y : ℂ) * Complex.I) * dyφe ((x₁ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y in Ioo y₀ y₁, Fe ((x₀ : ℂ) + (y : ℂ) * Complex.I) * dyφe ((x₀ : ℂ) + (y : ℂ) * Complex.I)) := by
  intro Fe dyφe
  set G1 : ℝ × ℝ → ℝ := fun z =>
    if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r then
      dx F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dy φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) +
      (F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - c) * dx (dy φ) ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
    else 0
  have _ := hr1
  have hi1p : Integrable G1 ((volume.restrict (Ioo x₀ x₁)).prod (volume.restrict (Ioo y₀ y₁))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi1p]
  have hinner : ∀ y ∈ Ioo y₀ y₁, ∫ x in Ioo x₀ x₁, G1 (x, y) =
      Fe ((x₁ : ℂ) + (y : ℂ) * Complex.I) * dyφe ((x₁ : ℂ) + (y : ℂ) * Complex.I) -
      Fe ((x₀ : ℂ) + (y : ℂ) * Complex.I) * dyφe ((x₀ : ℂ) + (y : ℂ) * Complex.I) := fun y _ => by
    by_cases hyr : |y| < r
    · have hy2lt : y ^ 2 < r ^ 2 := sq_lt_sq.2 (show |y| < |r| by rwa [abs_of_pos hr])
      set s := Real.sqrt (r ^ 2 - y ^ 2)
      have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
      have hs2 : s ^ 2 = r ^ 2 - y ^ 2 := Real.sq_sqrt (by linarith)
      have hsec : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ∈ ball (0 : ℂ) r ↔ x ∈ Ioo (-s) s := fun x => by
        rw [mem_ball_zero_iff, mem_Ioo]
        have hns : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by rw [norm_sq_eq_re_im]; simp
        constructor <;> intro h
        · have : x ^ 2 < s ^ 2 := by nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I)]
          exact ⟨by nlinarith, by nlinarith⟩
        · have : x ^ 2 < s ^ 2 := by nlinarith
          nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I)]
      have hcl_sec : ∀ x : ℝ, ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ r ↔ |x| ≤ s := fun x => by
        have hns : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by rw [norm_sq_eq_re_im]; simp
        constructor <;> intro h
        · have : x ^ 2 ≤ s ^ 2 := by nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I)]
          exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
        · have hx2 : x ^ 2 ≤ s ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
          nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I)]
      have hmem_cl : ∀ x ∈ Icc (-s) s, (x : ℂ) + (y : ℂ) * Complex.I ∈ closedBall (0 : ℂ) r := fun x hx' => by
        rw [mem_closedBall_zero_iff, hcl_sec]; exact abs_le.2 hx'
      have hF_sub_c : ContinuousOn (fun w : ℂ => F w - c) (closedBall (0 : ℂ) r) :=
        (hF.continuousOn.mono hcb_sub).sub continuousOn_const
      have hline_c : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (Icc (-s) s) :=
        (Complex.continuous_ofReal.add continuous_const).continuousOn
      have hg_c : ContinuousOn (fun x : ℝ => (F ((x : ℂ) + (y : ℂ) * Complex.I) - c) * dy φ ((x : ℂ) + (y : ℂ) * Complex.I)) (Icc (-s) s) :=
        (hF_sub_c.mul hdy_φ_c).comp hline_c hmem_cl
      have hg'_c : ContinuousOn (fun x : ℝ => dx F ((x : ℂ) + (y : ℂ) * Complex.I) * dy φ ((x : ℂ) + (y : ℂ) * Complex.I) +
          (F ((x : ℂ) + (y : ℂ) * Complex.I) - c) * dx (dy φ) ((x : ℂ) + (y : ℂ) * Complex.I)) (Icc (-s) s) :=
        ((hdx_F_c.mul hdy_φ_c).add (hF_sub_c.mul hdxy_c)).comp hline_c hmem_cl
      have hftc := integral_Ioo_inter_symm_ftc hx hs0 hg_c hg'_c
        (fun x hx' => rect_green_ball_deriv_x (hcb_sub (hmem_cl x ⟨hx'.1.le, hx'.2.le⟩)) hF hφ)
        (by rw [hF_bd _ (by have : ‖((-s : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = r ^ 2 := by rw [norm_sq_eq_re_im]; simp; linarith
                            nlinarith [norm_nonneg (((-s : ℝ) : ℂ) + (y : ℂ) * Complex.I)]), sub_self, zero_mul])
        (by rw [hF_bd _ (by have : ‖(s : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = r ^ 2 := by rw [norm_sq_eq_re_im]; simp; linarith
                            nlinarith [norm_nonneg ((s : ℂ) + (y : ℂ) * Complex.I)]), sub_self, zero_mul])
      have hL_eq : ∫ x in Ioo x₀ x₁, G1 (x, y) = ∫ x in Ioo x₀ x₁,
          (if x ∈ Ioo (-s) s then dx F ((x : ℂ) + (y : ℂ) * Complex.I) * dy φ ((x : ℂ) + (y : ℂ) * Complex.I) +
            (F ((x : ℂ) + (y : ℂ) * Complex.I) - c) * dx (dy φ) ((x : ℂ) + (y : ℂ) * Complex.I) else 0) :=
        setIntegral_congr_fun measurableSet_Ioo fun x _ => by
          dsimp only [G1]; by_cases h : x ∈ Ioo (-s) s
          · rw [ite_eq_left ((hsec x).2 h), ite_eq_left h]
          · rw [ite_eq_right (mt (hsec x).1 h), ite_eq_right h]
      have hR_eq : ∀ x : ℝ, (if |x| ≤ s then (F ((x : ℂ) + (y : ℂ) * Complex.I) - c) * dy φ ((x : ℂ) + (y : ℂ) * Complex.I) else 0) =
          Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dyφe ((x : ℂ) + (y : ℂ) * Complex.I) := fun x => by
        dsimp only [Fe, dyφe]; by_cases h : |x| ≤ s
        · rw [ite_eq_left h, ite_eq_left ((hcl_sec x).2 h), ite_eq_left ((hcl_sec x).2 h)]
        · rw [ite_eq_right h, ite_eq_right (mt (hcl_sec x).1 h), zero_mul]
      rw [hL_eq, hftc]; dsimp only; rw [hR_eq x₁, hR_eq x₀]
    · push Not at hyr
      have h0 : ∀ x ∈ Ioo x₀ x₁, G1 (x, y) = 0 := fun x _ => by
        dsimp only [G1]; rw [ite_eq_right fun hm => by
          rw [mem_ball_zero_iff] at hm
          have : x ^ 2 + y ^ 2 < r ^ 2 := by
            have := pow_lt_pow_left₀ hm (norm_nonneg _) (by norm_num : 2 ≠ 0)
            rw [norm_sq_eq_re_im] at this; simpa using this
          nlinarith [sq_abs y, sq_nonneg x, abs_nonneg y]]
      have hfe0 : ∀ x' : ℝ, Fe ((x' : ℂ) + (y : ℂ) * Complex.I) = 0 := fun x' => by
        dsimp only [Fe]; split_ifs with hle
        · have hsq : x' ^ 2 + y ^ 2 ≤ r ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) hle 2
            rw [norm_sq_eq_re_im] at this; simp at this; linarith
          have hnr : ‖(x' : ℂ) + (y : ℂ) * Complex.I‖ = r := by
            have : ‖(x' : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = r ^ 2 := by
              rw [norm_sq_eq_re_im]; simp; nlinarith [sq_abs y, sq_nonneg x', abs_nonneg y]
            nlinarith [norm_nonneg ((x' : ℂ) + (y : ℂ) * Complex.I)]
          rw [hF_bd _ hnr, sub_self]
        · rfl
      rw [setIntegral_congr_fun measurableSet_Ioo h0, integral_zero, hfe0 x₁, hfe0 x₀]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  have hcont := cont_ext_ball hr (hF.continuousOn.mono hcb_sub) hdy_φ_c hF_bd
  exact integral_sub
    (((hcont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    (((hcont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)

private lemma rect_green_ball_I2 {x₀ x₁ y₀ y₁ r c : ℝ} (hy : y₀ ≤ y₁) (hr : 0 < r) (hr1 : r < 1)
    {F φ : ℂ → ℝ} (hF : ContDiffOn ℝ 1 F unitDisk) (hφ : ContDiffOn ℝ 2 φ unitDisk)
    (hF_bd : ∀ z : ℂ, ‖z‖ = r → F z = c)
    (hcb_sub : closedBall (0 : ℂ) r ⊆ unitDisk)
    (hdy_F_c : ContinuousOn (dy F) (closedBall (0 : ℂ) r))
    (hdx_φ_c : ContinuousOn (dx φ) (closedBall (0 : ℂ) r))
    (hdyx_c : ContinuousOn (dy (dx φ)) (closedBall (0 : ℂ) r))
    (hi2 : IntegrableOn (fun z : ℝ × ℝ =>
      if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r then
        dy F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dx φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) +
        (F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - c) * dy (dx φ) ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
      else 0) (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁) volume) :
    let Fe : ℂ → ℝ := fun z => if ‖z‖ ≤ r then F z - c else 0
    let dxφe : ℂ → ℝ := fun z => if ‖z‖ ≤ r then dx φ z else 0
    ∫ z in Ioo x₀ x₁ ×ˢ Ioo y₀ y₁,
      (if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r then
        dy F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dx φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) +
        (F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - c) * dy (dx φ) ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
       else 0) =
      (∫ x in Ioo x₀ x₁, Fe ((x : ℂ) + (y₁ : ℂ) * Complex.I) * dxφe ((x : ℂ) + (y₁ : ℂ) * Complex.I)) -
      (∫ x in Ioo x₀ x₁, Fe ((x : ℂ) + (y₀ : ℂ) * Complex.I) * dxφe ((x : ℂ) + (y₀ : ℂ) * Complex.I)) := by
  intro Fe dxφe
  set G2 : ℝ × ℝ → ℝ := fun z =>
    if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r then
      dy F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dx φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) +
      (F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - c) * dy (dx φ) ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
    else 0
  have _ := hr1
  have hi2p : Integrable G2 ((volume.restrict (Ioo x₀ x₁)).prod (volume.restrict (Ioo y₀ y₁))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hi2p]
  have hinner : ∀ x ∈ Ioo x₀ x₁, ∫ y in Ioo y₀ y₁, G2 (x, y) =
      Fe ((x : ℂ) + (y₁ : ℂ) * Complex.I) * dxφe ((x : ℂ) + (y₁ : ℂ) * Complex.I) -
      Fe ((x : ℂ) + (y₀ : ℂ) * Complex.I) * dxφe ((x : ℂ) + (y₀ : ℂ) * Complex.I) := fun x _ => by
    by_cases hxr : |x| < r
    · have hx2lt : x ^ 2 < r ^ 2 := sq_lt_sq.2 (show |x| < |r| by rwa [abs_of_pos hr])
      set s := Real.sqrt (r ^ 2 - x ^ 2)
      have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
      have hs2 : s ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt (by linarith)
      have hsec : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ∈ ball (0 : ℂ) r ↔ y ∈ Ioo (-s) s := fun y => by
        rw [mem_ball_zero_iff, mem_Ioo]
        have hns : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by rw [norm_sq_eq_re_im]; simp
        constructor <;> intro h
        · have : y ^ 2 < s ^ 2 := by nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I)]
          exact ⟨by nlinarith, by nlinarith⟩
        · have : y ^ 2 < s ^ 2 := by nlinarith
          nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I)]
      have hcl_sec : ∀ y : ℝ, ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ r ↔ |y| ≤ s := fun y => by
        have hns : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by rw [norm_sq_eq_re_im]; simp
        constructor <;> intro h
        · have : y ^ 2 ≤ s ^ 2 := by nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I)]
          exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
        · have hy2 : y ^ 2 ≤ s ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
          nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I)]
      have hmem_cl : ∀ y ∈ Icc (-s) s, (x : ℂ) + (y : ℂ) * Complex.I ∈ closedBall (0 : ℂ) r := fun y hy' => by
        rw [mem_closedBall_zero_iff, hcl_sec]; exact abs_le.2 hy'
      have hF_sub_c : ContinuousOn (fun w : ℂ => F w - c) (closedBall (0 : ℂ) r) :=
        (hF.continuousOn.mono hcb_sub).sub continuousOn_const
      have hline_c : ContinuousOn (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (Icc (-s) s) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      have hg_c : ContinuousOn (fun y : ℝ => (F ((x : ℂ) + (y : ℂ) * Complex.I) - c) * dx φ ((x : ℂ) + (y : ℂ) * Complex.I)) (Icc (-s) s) :=
        (hF_sub_c.mul hdx_φ_c).comp hline_c hmem_cl
      have hg'_c : ContinuousOn (fun y : ℝ => dy F ((x : ℂ) + (y : ℂ) * Complex.I) * dx φ ((x : ℂ) + (y : ℂ) * Complex.I) +
          (F ((x : ℂ) + (y : ℂ) * Complex.I) - c) * dy (dx φ) ((x : ℂ) + (y : ℂ) * Complex.I)) (Icc (-s) s) :=
        ((hdy_F_c.mul hdx_φ_c).add (hF_sub_c.mul hdyx_c)).comp hline_c hmem_cl
      have hftc := integral_Ioo_inter_symm_ftc hy hs0 hg_c hg'_c
        (fun y hy' => rect_green_ball_deriv_y (hcb_sub (hmem_cl y ⟨hy'.1.le, hy'.2.le⟩)) hF hφ)
        (by rw [hF_bd _ (by have : ‖(x : ℂ) + ((-s : ℝ) : ℂ) * Complex.I‖ ^ 2 = r ^ 2 := by rw [norm_sq_eq_re_im]; simp; linarith
                            nlinarith [norm_nonneg ((x : ℂ) + ((-s : ℝ) : ℂ) * Complex.I)]), sub_self, zero_mul])
        (by rw [hF_bd _ (by have : ‖(x : ℂ) + (s : ℂ) * Complex.I‖ ^ 2 = r ^ 2 := by rw [norm_sq_eq_re_im]; simp; linarith
                            nlinarith [norm_nonneg ((x : ℂ) + (s : ℂ) * Complex.I)]), sub_self, zero_mul])
      have hL_eq : ∫ y in Ioo y₀ y₁, G2 (x, y) = ∫ y in Ioo y₀ y₁,
          (if y ∈ Ioo (-s) s then dy F ((x : ℂ) + (y : ℂ) * Complex.I) * dx φ ((x : ℂ) + (y : ℂ) * Complex.I) +
            (F ((x : ℂ) + (y : ℂ) * Complex.I) - c) * dy (dx φ) ((x : ℂ) + (y : ℂ) * Complex.I) else 0) :=
        setIntegral_congr_fun measurableSet_Ioo fun y _ => by
          dsimp only [G2]; by_cases h : y ∈ Ioo (-s) s
          · rw [ite_eq_left ((hsec y).2 h), ite_eq_left h]
          · rw [ite_eq_right (mt (hsec y).1 h), ite_eq_right h]
      have hR_eq : ∀ y : ℝ, (if |y| ≤ s then (F ((x : ℂ) + (y : ℂ) * Complex.I) - c) * dx φ ((x : ℂ) + (y : ℂ) * Complex.I) else 0) =
          Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dxφe ((x : ℂ) + (y : ℂ) * Complex.I) := fun y => by
        dsimp only [Fe, dxφe]; by_cases h : |y| ≤ s
        · rw [ite_eq_left h, ite_eq_left ((hcl_sec y).2 h), ite_eq_left ((hcl_sec y).2 h)]
        · rw [ite_eq_right h, ite_eq_right (mt (hcl_sec y).1 h), zero_mul]
      rw [hL_eq, hftc]; dsimp only; rw [hR_eq y₁, hR_eq y₀]
    · push Not at hxr
      have h0 : ∀ y ∈ Ioo y₀ y₁, G2 (x, y) = 0 := fun y _ => by
        dsimp only [G2]; rw [ite_eq_right fun hm => by
          rw [mem_ball_zero_iff] at hm
          have : x ^ 2 + y ^ 2 < r ^ 2 := by
            have := pow_lt_pow_left₀ hm (norm_nonneg _) (by norm_num : 2 ≠ 0)
            rw [norm_sq_eq_re_im] at this; simpa using this
          nlinarith [sq_abs x, sq_nonneg y, abs_nonneg x]]
      have hfe0 : ∀ y' : ℝ, Fe ((x : ℂ) + (y' : ℂ) * Complex.I) = 0 := fun y' => by
        dsimp only [Fe]; split_ifs with hle
        · have hsq : x ^ 2 + y' ^ 2 ≤ r ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) hle 2
            rw [norm_sq_eq_re_im] at this; simp at this; linarith
          have hx2ge : r ^ 2 ≤ x ^ 2 := by
            have := pow_le_pow_left₀ hr.le hxr 2; rwa [sq_abs] at this
          have hnr : ‖(x : ℂ) + (y' : ℂ) * Complex.I‖ = r := by
            have h1 : ‖(x : ℂ) + (y' : ℂ) * Complex.I‖ ^ 2 = r ^ 2 := by
              rw [norm_sq_eq_re_im]; simp; linarith [sq_nonneg y']
            exact le_antisymm hle (by nlinarith [norm_nonneg ((x : ℂ) + (y' : ℂ) * Complex.I), hr])
          rw [hF_bd _ hnr, sub_self]
        · rfl
      rw [setIntegral_congr_fun measurableSet_Ioo h0, integral_zero, hfe0 y₁, hfe0 y₀]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  have hcont := cont_ext_ball hr (hF.continuousOn.mono hcb_sub) hdx_φ_c hF_bd
  exact integral_sub
    (((hcont.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    (((hcont.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)

/-- Green's identity on a rectangle intersected with ball 0 r (0 < r < 1). -/
lemma rect_green_ball {x₀ x₁ y₀ y₁ r c : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (hr : 0 < r) (hr1 : r < 1)
    {F φ : ℂ → ℝ} (hF : ContDiffOn ℝ 1 F unitDisk) (hφ : ContDiffOn ℝ 2 φ unitDisk)
    (hF_bd : ∀ z : ℂ, ‖z‖ = r → F z = c) :
    let Fe : ℂ → ℝ := fun z => if ‖z‖ ≤ r then F z - c else 0
    let dxφe : ℂ → ℝ := fun z => if ‖z‖ ≤ r then dx φ z else 0
    let dyφe : ℂ → ℝ := fun z => if ‖z‖ ≤ r then dy φ z else 0
    ∫ z in (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁ : Set (ℝ × ℝ)),
      (if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r then
        dx F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dy φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) -
        dy F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dx φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
       else 0) =
      (∫ y in Ioo y₀ y₁, Fe ((x₁ : ℂ) + (y : ℂ) * Complex.I) * dyφe ((x₁ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y in Ioo y₀ y₁, Fe ((x₀ : ℂ) + (y : ℂ) * Complex.I) * dyφe ((x₀ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ x in Ioo x₀ x₁, Fe ((x : ℂ) + (y₁ : ℂ) * Complex.I) * dxφe ((x : ℂ) + (y₁ : ℂ) * Complex.I)) +
      (∫ x in Ioo x₀ x₁, Fe ((x : ℂ) + (y₀ : ℂ) * Complex.I) * dxφe ((x : ℂ) + (y₀ : ℂ) * Complex.I)) := by
  intro Fe dxφe dyφe
  have hcb_sub : closedBall (0 : ℂ) r ⊆ unitDisk := fun w hw => by
    rw [unitDisk, mem_ball_zero_iff]; exact lt_of_le_of_lt (by simpa [mem_closedBall_zero_iff] using hw) hr1
  obtain ⟨hdx_φ_c, hdy_φ_c, hdxy_c, hdyx_c, hsym⟩ := c2_partials_contOn hr1 hφ
  have hdx_F_c : ContinuousOn (dx F) (closedBall (0 : ℂ) r) := fun w hw => by
    have hcd := hF.contDiffAt (unitDisk_isOpen.mem_nhds (hcb_sub hw))
    have hev : dx F =ᶠ[𝓝 w] fun u => (fderiv ℝ F u) 1 :=
      Filter.eventually_of_mem (hcd.eventually (by norm_num)) fun u hu =>
        dx_eq_fderiv ((show ContDiffAt ℝ 1 F u from hu).differentiableAt (by norm_num))
    exact (((hcd.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const).congr hev.symm).continuousWithinAt
  have hdy_F_c : ContinuousOn (dy F) (closedBall (0 : ℂ) r) := fun w hw => by
    have hcd := hF.contDiffAt (unitDisk_isOpen.mem_nhds (hcb_sub hw))
    have hev : dy F =ᶠ[𝓝 w] fun u => (fderiv ℝ F u) Complex.I :=
      Filter.eventually_of_mem (hcd.eventually (by norm_num)) fun u hu =>
        dy_eq_fderiv ((show ContDiffAt ℝ 1 F u from hu).differentiableAt (by norm_num))
    exact (((hcd.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const).congr hev.symm).continuousWithinAt
  have hi_G : ∀ {q : ℂ → ℝ}, ContinuousOn q (closedBall (0 : ℂ) r) →
      IntegrableOn (fun z : ℝ × ℝ => if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r then q ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) else 0)
        (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁) volume := fun {q} hq => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hq
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (mem_closedBall_self hr.le))
    have hfin : IsFiniteMeasure (volume.restrict (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    have hc_emb : Continuous (fun z : ℝ × ℝ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hS_open : IsOpen {z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r} := isOpen_ball.preimage hc_emb
    refine (integrable_const M).mono' ?_ (Eventually.of_forall fun z => by
      by_cases hz : (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r
      · rw [ite_eq_left hz]; exact hM _ (ball_subset_closedBall hz)
      · rw [ite_eq_right hz, norm_zero]; exact hM0)
    have hcm : ContinuousOn (fun z : ℝ × ℝ => q ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)) {z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r} :=
      hq.comp hc_emb.continuousOn fun _ hz => ball_subset_closedBall hz
    have hle_m : (volume.restrict (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁)).restrict
        {z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r} ≤
        volume.restrict {z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r} := by
      rw [Measure.restrict_restrict hS_open.measurableSet]
      exact Measure.restrict_mono inter_subset_left le_rfl
    have hm : AEStronglyMeasurable ({z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r}.indicator
        (fun z : ℝ × ℝ => q ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))) (volume.restrict (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁)) :=
      (aestronglyMeasurable_indicator_iff hS_open.measurableSet).2
        ((hcm.aestronglyMeasurable hS_open.measurableSet).mono_measure hle_m)
    exact hm.congr (Eventually.of_forall fun z => by
      change ({z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r}.indicator
        (fun z : ℝ × ℝ => q ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)) z) =
        if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r then q ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) else 0
      rfl)
  set G1 : ℝ × ℝ → ℝ := fun z =>
    if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r then
      dx F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dy φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) +
      (F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - c) * dx (dy φ) ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
    else 0
  set G2 : ℝ × ℝ → ℝ := fun z =>
    if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r then
      dy F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dx φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) +
      (F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - c) * dy (dx φ) ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
    else 0
  have hi1 : IntegrableOn G1 (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁) volume :=
    hi_G ((hdx_F_c.mul hdy_φ_c).add (((hF.continuousOn.mono hcb_sub).sub continuousOn_const).mul hdxy_c))
  have hi2 : IntegrableOn G2 (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁) volume :=
    hi_G ((hdy_F_c.mul hdx_φ_c).add (((hF.continuousOn.mono hcb_sub).sub continuousOn_const).mul hdyx_c))
  have hsplit : ∫ z in Ioo x₀ x₁ ×ˢ Ioo y₀ y₁,
      (if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r then
        dx F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dy φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) -
        dy F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dx φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
       else 0) =
      (∫ z in Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, G1 z) - (∫ z in Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, G2 z) := by
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun z _ => ?_
    dsimp only [G1, G2]
    by_cases hz : (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r
    · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left hz, hsym _ hz]; ring
    · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right hz, sub_zero]
  have hI1 := rect_green_ball_I1 hx hr hr1 hF hφ hF_bd hcb_sub hdx_F_c hdy_φ_c hdxy_c hi1
  have hI2 := rect_green_ball_I2 hy hr hr1 hF hφ hF_bd hcb_sub hdy_F_c hdx_φ_c hdyx_c hi2
  rw [hsplit, hI1, hI2]; ring

/-- Green's identity on a rectangle intersected with unitDisk (limit r → 1⁻ from rect_green_ball). -/
lemma rect_green_unitDisk {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    {F φ : ℂ → ℝ} (hF : ContDiffOn ℝ 1 F unitDisk) (hF_c : ContinuousOn F (closure unitDisk))
    (hF_rad : ∃ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) ∧ ∀ z ∈ closure unitDisk, F z = G (‖z‖ ^ 2))
    (hF_zero : ∀ z : ℂ, ‖z‖ = 1 → F z = 0)
    (hφ : ContDiffOn ℝ 2 φ unitDisk)
    (hdxφ_c : ContinuousOn (dx φ) (closure unitDisk))
    (hdyφ_c : ContinuousOn (dy φ) (closure unitDisk))
    (hdxF_bd : ∃ M : ℝ, ∀ z ∈ unitDisk, ‖dx F z‖ ≤ M ∧ ‖dy F z‖ ≤ M) :
    let Fe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then F z else 0
    let dxφe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then dx φ z else 0
    let dyφe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then dy φ z else 0
    ∫ z in (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁ : Set (ℝ × ℝ)),
      (if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ unitDisk then
        dx F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dy φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) -
        dy F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dx φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
       else 0) =
      (∫ y in Ioo y₀ y₁, Fe ((x₁ : ℂ) + (y : ℂ) * Complex.I) * dyφe ((x₁ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y in Ioo y₀ y₁, Fe ((x₀ : ℂ) + (y : ℂ) * Complex.I) * dyφe ((x₀ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ x in Ioo x₀ x₁, Fe ((x : ℂ) + (y₁ : ℂ) * Complex.I) * dxφe ((x : ℂ) + (y₁ : ℂ) * Complex.I)) +
      (∫ x in Ioo x₀ x₁, Fe ((x : ℂ) + (y₀ : ℂ) * Complex.I) * dxφe ((x : ℂ) + (y₀ : ℂ) * Complex.I)) := by
  intro Fe dxφe dyφe
  obtain ⟨G, hG_c, hFG⟩ := hF_rad
  obtain ⟨MF, hMF⟩ := hdxF_bd
  obtain ⟨Mdx, hMdx⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hdxφ_c
  obtain ⟨Mdy, hMdy⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hdyφ_c
  obtain ⟨MG, hMG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hG_c
  have hMF0 : 0 ≤ MF := le_trans (norm_nonneg _) (hMF 0 (mem_ball_self (by norm_num))).1
  have hMdx0 : 0 ≤ Mdx := le_trans (norm_nonneg _) (hMdx 0 (subset_closure (by simp [unitDisk])))
  have hMdy0 : 0 ≤ Mdy := le_trans (norm_nonneg _) (hMdy 0 (subset_closure (by simp [unitDisk])))
  have hMG0 : 0 ≤ MG := le_trans (norm_nonneg _) (hMG 0 ⟨le_rfl, by norm_num⟩)
  have hG1 : G 1 = 0 := by
    have := hFG 1 (by rw [unitDisk_closure, mem_closedBall_zero_iff]; simp)
    rw [hF_zero 1 (by simp)] at this; simpa using this.symm
  have hG_lim : Tendsto (fun r : ℝ => G (r ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    rw [← hG1]
    refine (hG_c 1 ⟨by norm_num, le_refl _⟩).tendsto.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [one_pow] using ((continuous_pow 2).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      exact ⟨sq_nonneg r, by nlinarith [hr.1, hr.2]⟩
  have hL : Tendsto (fun r : ℝ =>
      ∫ z in (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁ : Set (ℝ × ℝ)),
        (if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r then
          dx F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dy φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) -
          dy F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dx φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
         else 0))
      (𝓝[<] 1) (𝓝 (∫ z in (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁ : Set (ℝ × ℝ)),
        (if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ unitDisk then
          dx F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dy φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) -
          dy F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dx φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
         else 0))) := by
    have hfin : IsFiniteMeasure (volume.restrict (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    have hc_emb : Continuous (fun z : ℝ × ℝ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => MF * Mdy + MF * Mdx) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      have hS_open : IsOpen {z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r} := isOpen_ball.preimage hc_emb
      obtain ⟨hdx_φ_r, hdy_φ_r, _, _, _⟩ := c2_partials_contOn hr.2 hφ
      have hcb_sub : closedBall (0 : ℂ) r ⊆ unitDisk := fun w hw => by
        rw [unitDisk, mem_ball_zero_iff]; exact lt_of_le_of_lt (by simpa [mem_closedBall_zero_iff] using hw) hr.2
      have hdx_F_r : ContinuousOn (dx F) (closedBall (0 : ℂ) r) := fun w hw => by
        have hcd := hF.contDiffAt (unitDisk_isOpen.mem_nhds (hcb_sub hw))
        have hev : dx F =ᶠ[𝓝 w] fun u => (fderiv ℝ F u) 1 :=
          Filter.eventually_of_mem (hcd.eventually (by norm_num)) fun u hu =>
            dx_eq_fderiv ((show ContDiffAt ℝ 1 F u from hu).differentiableAt (by norm_num))
        exact (((hcd.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const).congr hev.symm).continuousWithinAt
      have hdy_F_r : ContinuousOn (dy F) (closedBall (0 : ℂ) r) := fun w hw => by
        have hcd := hF.contDiffAt (unitDisk_isOpen.mem_nhds (hcb_sub hw))
        have hev : dy F =ᶠ[𝓝 w] fun u => (fderiv ℝ F u) Complex.I :=
          Filter.eventually_of_mem (hcd.eventually (by norm_num)) fun u hu =>
            dy_eq_fderiv ((show ContDiffAt ℝ 1 F u from hu).differentiableAt (by norm_num))
        exact (((hcd.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const).congr hev.symm).continuousWithinAt
      have hcm : ContinuousOn (fun z : ℝ × ℝ =>
          dx F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dy φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) -
          dy F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dx φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))
          {z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r} :=
        ((hdx_F_r.mul hdy_φ_r).sub (hdy_F_r.mul hdx_φ_r)).comp hc_emb.continuousOn fun _ hz => ball_subset_closedBall hz
      have hle_m : (volume.restrict (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁)).restrict
          {z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r} ≤
          volume.restrict {z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r} := by
        rw [Measure.restrict_restrict hS_open.measurableSet]
        exact Measure.restrict_mono inter_subset_left le_rfl
      have hm : AEStronglyMeasurable ({z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r}.indicator
          (fun z : ℝ × ℝ =>
            dx F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dy φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) -
            dy F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dx φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)))
          (volume.restrict (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁)) :=
        (aestronglyMeasurable_indicator_iff hS_open.measurableSet).2
          ((hcm.aestronglyMeasurable hS_open.measurableSet).mono_measure hle_m)
      exact hm.congr (Eventually.of_forall fun z => by
        change ({z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r}.indicator _ z) =
          if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r then _ else 0
        rfl)
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      refine Eventually.of_forall fun z => ?_
      by_cases hz : (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ ball (0 : ℂ) r
      · rw [ite_eq_left hz]
        have hzD : (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ unitDisk := ball_subset_ball hr.2.le hz
        calc ‖dx F _ * dy φ _ - dy F _ * dx φ _‖
            ≤ ‖dx F _ * dy φ _‖ + ‖dy F _ * dx φ _‖ := norm_sub_le _ _
          _ = ‖dx F _‖ * ‖dy φ _‖ + ‖dy F _‖ * ‖dx φ _‖ := by rw [norm_mul, norm_mul]
          _ ≤ MF * Mdy + MF * Mdx := add_le_add
                (mul_le_mul (hMF _ hzD).1 (hMdy _ (subset_closure hzD)) (norm_nonneg _) hMF0)
                (mul_le_mul (hMF _ hzD).2 (hMdx _ (subset_closure hzD)) (norm_nonneg _) hMF0)
      · rw [ite_eq_right hz, norm_zero]; positivity
    · refine Eventually.of_forall fun z => ?_
      by_cases hzD : (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ unitDisk
      · have hlt : ‖(z.1 : ℂ) + (z.2 : ℂ) * Complex.I‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hzD
        rw [ite_eq_left hzD]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hlt] with r hr
        rw [ite_eq_left (by rw [mem_ball_zero_iff]; exact hr.1)]
      · rw [ite_eq_right hzD]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
        rw [ite_eq_right (fun hm => hzD (ball_subset_ball hr.2.le hm))]
  have hline_lim : ∀ (a b : ℝ) (line : ℝ → ℂ) (q : ℂ → ℝ) (Mq : ℝ),
      Continuous line → ContinuousOn q (closure unitDisk) → (∀ w ∈ closure unitDisk, ‖q w‖ ≤ Mq) → 0 ≤ Mq →
      Tendsto (fun r : ℝ => ∫ s in Ioo a b,
          (if ‖line s‖ ≤ r then F (line s) - G (r ^ 2) else 0) * (if ‖line s‖ ≤ r then q (line s) else 0))
        (𝓝[<] 1) (𝓝 (∫ s in Ioo a b, Fe (line s) * (if ‖line s‖ ≤ 1 then q (line s) else 0))) := by
    intro a b line q Mq hline hq hMq hMq0
    have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * MG * Mq) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      have hcb_sub : closedBall (0 : ℂ) r ⊆ closure unitDisk := by rw [unitDisk_closure]; exact closedBall_subset_closedBall hr.2.le
      have hcont := cont_ext_ball hr.1 (hF_c.mono hcb_sub) (hq.mono hcb_sub) fun w hw => by
        rw [hFG w (hcb_sub (by rw [mem_closedBall_zero_iff]; exact hw.le)), hw]
      exact (hcont.comp hline).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      refine Eventually.of_forall fun s => ?_
      by_cases hle : ‖line s‖ ≤ r
      · rw [ite_eq_left hle, ite_eq_left hle, norm_mul]
        have hm : line s ∈ closure unitDisk := by rw [unitDisk_closure, mem_closedBall_zero_iff]; linarith [hr.2]
        have hF_bd : ‖F (line s)‖ ≤ MG := by
          rw [hFG _ hm]; exact hMG _ ⟨sq_nonneg _, by nlinarith [norm_nonneg (line s), hr.2]⟩
        have hGr_bd : ‖G (r ^ 2)‖ ≤ MG := hMG _ ⟨sq_nonneg _, by nlinarith [hr.1, hr.2]⟩
        exact mul_le_mul ((norm_sub_le _ _).trans (by linarith)) (hMq _ hm) (norm_nonneg _) (by positivity)
      · rw [ite_eq_right hle, zero_mul, norm_zero]; positivity
    · refine Eventually.of_forall fun s => ?_
      by_cases hlt : ‖line s‖ < 1
      · have hm : line s ∈ closure unitDisk := by rw [unitDisk_closure, mem_closedBall_zero_iff]; exact hlt.le
        have hlim : Tendsto (fun r : ℝ => (F (line s) - G (r ^ 2)) * q (line s)) (𝓝[<] 1) (𝓝 (Fe (line s) * (if ‖line s‖ ≤ 1 then q (line s) else 0))) := by
          dsimp only [Fe]; rw [ite_eq_left hlt.le, ite_eq_left hlt.le]
          simpa using (tendsto_const_nhds.sub hG_lim).mul tendsto_const_nhds
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hlt] with r hr
        rw [ite_eq_left hr.1.le, ite_eq_left hr.1.le]
      · push Not at hlt
        have hR : Fe (line s) * (if ‖line s‖ ≤ 1 then q (line s) else 0) = 0 := by
          dsimp only [Fe]; split_ifs with hle
          · rw [hF_zero _ (le_antisymm hle hlt), zero_mul]
          · rw [zero_mul]
        rw [hR]; refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
        rw [ite_eq_right (by linarith [hr.2] : ¬ ‖line s‖ ≤ r), zero_mul]
  have hR1 := hline_lim y₀ y₁ (fun y => (x₁ : ℂ) + (y : ℂ) * Complex.I) (dy φ) Mdy
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) hdyφ_c hMdy hMdy0
  have hR2 := hline_lim y₀ y₁ (fun y => (x₀ : ℂ) + (y : ℂ) * Complex.I) (dy φ) Mdy
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) hdyφ_c hMdy hMdy0
  have hR3 := hline_lim x₀ x₁ (fun x => (x : ℂ) + (y₁ : ℂ) * Complex.I) (dx φ) Mdx
    (Complex.continuous_ofReal.add continuous_const) hdxφ_c hMdx hMdx0
  have hR4 := hline_lim x₀ x₁ (fun x => (x : ℂ) + (y₀ : ℂ) * Complex.I) (dx φ) Mdx
    (Complex.continuous_ofReal.add continuous_const) hdxφ_c hMdx hMdx0
  have hR := ((hR1.sub hR2).sub hR3).add hR4
  have hL' := hR.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    exact (rect_green_ball hx hy hr.1 hr.2 hF hφ (fun z hz => by
      rw [hFG z (by rw [unitDisk_closure, mem_closedBall_zero_iff]; linarith [hr.2]), hz])).symm)
  exact tendsto_nhds_unique hL hL'

/-- Fubini pigeonhole: for nonnegative continuous g on closure unitDisk, there exists t ∈ (0, d/2)
    such that the sum of line integrals of g along all lines y = k*d ± t and x = k*d ± t is ≤ (4/d) * ∫_D g. -/

lemma sq_integral_sqrt_le {a b : ℝ} (hab : a ≤ b) {q : ℝ → ℝ}
    (hq_int : IntegrableOn q (Ioo a b) volume) (hq_nn : ∀ s ∈ Ioo a b, 0 ≤ q s)
    (hsq_int : IntegrableOn (fun s => Real.sqrt (q s)) (Ioo a b) volume) :
    (∫ s in Ioo a b, Real.sqrt (q s)) ^ 2 ≤ (b - a) * ∫ s in Ioo a b, q s := by
  by_cases hlen : b = a
  · subst hlen; simp
  have hL : 0 < b - a := by linarith [lt_of_le_of_ne hab (Ne.symm hlen)]
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  set I := ∫ s in Ioo a b, Real.sqrt (q s)
  set L := b - a
  have hnn : 0 ≤ ∫ s in Ioo a b, (Real.sqrt (q s) - I / L) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
  have hi_sub : IntegrableOn (fun s => q s - 2 * (I / L) * Real.sqrt (q s)) (Ioo a b) volume :=
    hq_int.sub (hsq_int.const_mul _)
  have hi_m : IntegrableOn (fun s => 2 * (I / L) * Real.sqrt (q s)) (Ioo a b) volume := hsq_int.const_mul _
  have hexp : ∫ s in Ioo a b, (Real.sqrt (q s) - I / L) ^ 2 =
      (∫ s in Ioo a b, q s) - 2 * (I / L) * I + (I / L) ^ 2 * L := by
    have hcongr : ∫ s in Ioo a b, (Real.sqrt (q s) - I / L) ^ 2 =
        ∫ s in Ioo a b, ((q s - 2 * (I / L) * Real.sqrt (q s)) + (I / L) ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs => by
        have := Real.sq_sqrt (hq_nn s hs); nlinarith
    rw [hcongr, integral_add hi_sub (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)),
        integral_sub hq_int hi_m, integral_const_mul, setIntegral_const, smul_eq_mul,
        measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le, mul_comm L]
  rw [hexp] at hnn
  have : L * ((∫ s in Ioo a b, q s) - 2 * (I / L) * I + (I / L) ^ 2 * L) = L * (∫ s in Ioo a b, q s) - I ^ 2 := by
    field_simp [hL.ne']; ring
  nlinarith

/-- Helper: finite Cauchy-Schwarz (∑ a_k b_k)^2 ≤ (∑ a_k^2)(∑ b_k^2) for lists. -/
lemma list_cauchy_schwarz {α : Type*} (l : List α) (a b : α → ℝ)
    (ha : ∀ x ∈ l, 0 ≤ a x) (hb : ∀ x ∈ l, 0 ≤ b x) :
    (l.map fun x => a x * b x).sum ^ 2 ≤ (l.map fun x => a x ^ 2).sum * (l.map fun x => b x ^ 2).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hih := ih (fun y hy => ha y (List.mem_cons_of_mem x hy)) (fun y hy => hb y (List.mem_cons_of_mem x hy))
    have ha2 : 0 ≤ (xs.map fun y => a y ^ 2).sum := List.sum_nonneg fun r hr => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hr; exact sq_nonneg _
    have hb2 : 0 ≤ (xs.map fun y => b y ^ 2).sum := List.sum_nonneg fun r hr => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hr; exact sq_nonneg _
    have hsq : 0 ≤ (a x * Real.sqrt (xs.map fun y => b y ^ 2).sum -
        b x * Real.sqrt (xs.map fun y => a y ^ 2).sum) ^ 2 := sq_nonneg _
    have hprod : (xs.map fun y => a y * b y).sum ≤
        Real.sqrt (xs.map fun y => a y ^ 2).sum * Real.sqrt (xs.map fun y => b y ^ 2).sum := by
      have hs1 := Real.sq_sqrt (mul_nonneg ha2 hb2)
      rw [← Real.sqrt_mul ha2]
      have hnn : 0 ≤ (xs.map fun y => a y * b y).sum := List.sum_nonneg fun r hr => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
        exact mul_nonneg (ha y (List.mem_cons_of_mem x hy)) (hb y (List.mem_cons_of_mem x hy))
      exact (Real.le_sqrt hnn (mul_nonneg ha2 hb2)).2 hih
    have hcross : a x * b x * (xs.map fun y => a y * b y).sum ≤
        a x * b x * (Real.sqrt (xs.map fun y => a y ^ 2).sum * Real.sqrt (xs.map fun y => b y ^ 2).sum) :=
      mul_le_mul_of_nonneg_left hprod (mul_nonneg (ha x (List.mem_cons_self ..)) (hb x (List.mem_cons_self ..)))
    have hmid : 2 * (a x * b x * (Real.sqrt (xs.map fun y => a y ^ 2).sum * Real.sqrt (xs.map fun y => b y ^ 2).sum)) ≤
        a x ^ 2 * (xs.map fun y => b y ^ 2).sum + b x ^ 2 * (xs.map fun y => a y ^ 2).sum := by
      have hs_a := Real.sq_sqrt ha2; have hs_b := Real.sq_sqrt hb2
      nlinarith [hsq, hs_a, hs_b]
    nlinarith [hih, hcross, hmid]

/-- Helper: cycle sum of a vertex difference equals 0. -/
lemma cycle_telescope {γ : List DEdge} (hcyc : IsDirCycle γ) (f : GVert → ℝ) :
    (γ.map fun e => f e.2 - f e.1).sum = 0 := by
  have hch : ∀ (l : List DEdge) (hl : l ≠ []), l.IsChain (fun a b => a.2 = b.1) →
      (l.map fun e => f e.2 - f e.1).sum = f (l.getLast hl).2 - f (l.head hl).1 := by
    intro l hl hc
    induction l with
    | nil => exact absurd rfl hl
    | cons a as iha =>
      cases as with
      | nil => simp
      | cons b bs =>
        have hab : a.2 = b.1 := (List.isChain_cons_cons.1 hc).1
        have hcr := (List.isChain_cons_cons.1 hc).2
        have hrec := iha (List.cons_ne_nil b bs) hcr
        rw [List.map_cons, List.sum_cons, hrec, List.head_cons, hab]
        change f b.1 - f a.1 + (f ((b :: bs).getLast (List.cons_ne_nil b bs)).2 - f b.1) =
          f ((b :: bs).getLast (List.cons_ne_nil b bs)).2 - f a.1
        ring
  cases γ with
  | nil => exact False.elim hcyc
  | cons a as =>
    rw [hch (a :: as) (List.cons_ne_nil a as) hcyc.1, List.head_cons, hcyc.2, sub_self]

/-- Helper: distance between any two vertices on a directed cycle is at most total edge length. -/
lemma cycle_dist_le_len {γ : List DEdge} (hcyc : IsDirCycle γ) (pos : GVert → ℂ)
    {u v : GVert} (hu : ∃ e ∈ γ, e.1 = u ∨ e.2 = u) (hv : ∃ e ∈ γ, e.1 = v ∨ e.2 = v) :
    ‖pos u - pos v‖ ≤ (γ.map fun e => ‖pos e.2 - pos e.1‖).sum := by
  have hseg : ∀ (m : List DEdge) (hm : m ≠ []), m.IsChain (fun a b => a.2 = b.1) →
      ‖pos (m.getLast hm).2 - pos (m.head hm).1‖ ≤ (m.map fun e => ‖pos e.2 - pos e.1‖).sum := by
    intro m hm hcm
    induction m with
    | nil => exact absurd rfl hm
    | cons a as ih =>
      cases as with
      | nil => simp
      | cons b bs =>
        have hab : a.2 = b.1 := (List.isChain_cons_cons.1 hcm).1
        have hcr := (List.isChain_cons_cons.1 hcm).2
        have hrec := ih (List.cons_ne_nil b bs) hcr
        rw [List.map_cons, List.sum_cons, List.getLast_cons (List.cons_ne_nil b bs), List.head_cons]
        rw [List.head_cons] at hrec
        have htr : ‖pos ((b :: bs).getLast (List.cons_ne_nil b bs)).2 - pos a.1‖ ≤
            ‖pos a.2 - pos a.1‖ + ‖pos ((b :: bs).getLast (List.cons_ne_nil b bs)).2 - pos b.1‖ := by
          rw [hab, show pos ((b :: bs).getLast (List.cons_ne_nil b bs)).2 - pos a.1 =
              (pos b.1 - pos a.1) + (pos ((b :: bs).getLast (List.cons_ne_nil b bs)).2 - pos b.1) by ring]
          exact norm_add_le _ _
        linarith
  have hvert : ∀ (l : List DEdge), l.IsChain (fun a b => a.2 = b.1) →
      ∀ (x y : GVert), (∃ i j : Fin l.length, i.1 ≤ j.1 ∧ (l[i]).1 = x ∧ (l[j]).2 = y) →
      ‖pos y - pos x‖ ≤ (l.map fun e => ‖pos e.2 - pos e.1‖).sum := by
    intro l hc x y ⟨i, j, hij, hx, hy⟩
    let sub : List DEdge := (l.drop i.1).take (j.1 - i.1 + 1)
    have hsub_len : sub.length = j.1 - i.1 + 1 := by
      dsimp only [sub]; rw [List.length_take, List.length_drop]; omega
    have hsub_ne : sub ≠ [] := by
      intro h; rw [h, List.length_nil] at hsub_len; omega
    have hsub_ch : sub.IsChain (fun a b => a.2 = b.1) := isChain_take _ (isChain_drop _ hc)
    have hsub_head : sub.head hsub_ne = l[i] := by
      rw [List.head_eq_getElem_zero]
      dsimp only [sub]; rw [List.getElem_take, List.getElem_drop]; simp
    have hsub_last : sub.getLast hsub_ne = l[j] := by
      rw [List.getLast_eq_getElem]
      have hidx : sub.length - 1 = j.1 - i.1 := by omega
      have h1 : sub[sub.length - 1]'(by omega) = sub[j.1 - i.1]'(by omega) := by congr 1
      rw [h1]; dsimp only [sub]; rw [List.getElem_take, List.getElem_drop]
      congr 1; omega
    have h1 := hseg sub hsub_ne hsub_ch
    rw [hsub_head, hsub_last, hx, hy] at h1
    have hsub_sum_le : ∀ {m₁ m₂ : List ℝ}, m₁.Sublist m₂ → (∀ x ∈ m₂, 0 ≤ x) → m₁.sum ≤ m₂.sum := by
      intro m₁ m₂ hs hnn
      induction hs with
      | slnil => exact le_rfl
      | cons a _ ih =>
        rw [List.sum_cons]
        have := ih (fun x hx => hnn x (List.mem_cons_of_mem a hx))
        linarith [hnn a (List.mem_cons_self ..)]
      | cons_cons a _ ih =>
        rw [List.sum_cons, List.sum_cons]
        linarith [ih (fun x hx => hnn x (List.mem_cons_of_mem a hx))]
    have hsl : sub.Sublist l := (List.take_sublist _ _).trans (List.drop_sublist _ _)
    exact h1.trans (hsub_sum_le (hsl.map fun e => ‖pos e.2 - pos e.1‖) fun r hr => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr; exact norm_nonneg _)
  cases hγeq : γ with
  | nil => rw [hγeq] at hcyc; exact False.elim hcyc
  | cons a as =>
    rw [hγeq] at hcyc hu hv
    set l := a :: as
    have hl_ne : l ≠ [] := List.cons_ne_nil a as
    have hfind : ∀ w : GVert, (∃ e ∈ l, e.1 = w ∨ e.2 = w) → ∃ i : Fin l.length, (l[i]).1 = w := fun w ⟨e, he, hor⟩ => by
      obtain ⟨i, hi, heq_i⟩ := List.mem_iff_getElem.1 he
      rcases hor with h1 | h2
      · exact ⟨⟨i, hi⟩, by simpa [heq_i] using h1⟩
      · by_cases hlt : i + 1 < l.length
        · have hch_i : (l[i]'(by omega)).2 = (l[i + 1]'hlt).1 := List.isChain_iff_getElem.1 hcyc.1 i hlt
          exact ⟨⟨i + 1, hlt⟩, by
            change (l[i + 1]'hlt).1 = w
            rw [← hch_i, heq_i, h2]⟩
        · have hieq : i = l.length - 1 := by omega
          have hgl : l.getLast hl_ne = l[i] := by rw [List.getLast_eq_getElem]; congr 1; omega
          have h0 : (l[0]'(List.length_pos_of_ne_nil hl_ne)).1 = w := by
            have := hcyc.2
            change (l.getLast hl_ne).2 = a.1 at this
            rw [hgl, heq_i, h2] at this
            exact this.symm
          exact ⟨⟨0, List.length_pos_of_ne_nil hl_ne⟩, h0⟩
    obtain ⟨iu, hiu⟩ := hfind u hu
    obtain ⟨iv, hiv⟩ := hfind v hv
    rcases le_or_gt iv.1 iu.1 with hle | hlt
    · by_cases heq : iv.1 = iu.1
      · have huv : u = v := by
          have hf : iu = iv := Fin.ext heq.symm
          rw [hf] at hiu; exact hiu.symm.trans hiv
        rw [huv, sub_self, norm_zero]
        exact List.sum_nonneg fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr; exact norm_nonneg _
      · have hiup : iu.1 - 1 + 1 < l.length := by have := iu.2; omega
        have hch_j : (l[iu.1 - 1]'(by omega)).2 = (l[iu.1]'iu.2).1 := by
          have h : (l[iu.1 - 1]'(by omega)).2 = (l[iu.1 - 1 + 1]'hiup).1 :=
            List.isChain_iff_getElem.1 hcyc.1 (iu.1 - 1) hiup
          have heq_idx : iu.1 - 1 + 1 = iu.1 := by omega
          simpa [heq_idx] using h
        exact hvert l hcyc.1 v u ⟨iv, ⟨iu.1 - 1, by omega⟩, by dsimp only; omega, hiv, hch_j.trans hiu⟩
    · rw [norm_sub_rev (pos u) (pos v)]
      have hivp : iv.1 - 1 + 1 < l.length := by have := iv.2; omega
      have hch_j : (l[iv.1 - 1]'(by omega)).2 = (l[iv.1]'iv.2).1 := by
        have h : (l[iv.1 - 1]'(by omega)).2 = (l[iv.1 - 1 + 1]'hivp).1 :=
          List.isChain_iff_getElem.1 hcyc.1 (iv.1 - 1) hivp
        have heq_idx : iv.1 - 1 + 1 = iv.1 := by omega
        simpa [heq_idx] using h
      exact hvert l hcyc.1 u v ⟨iu, ⟨iv.1 - 1, by omega⟩, by dsimp only; omega, hiu, hch_j.trans hiv⟩

end SingleWellRefute
