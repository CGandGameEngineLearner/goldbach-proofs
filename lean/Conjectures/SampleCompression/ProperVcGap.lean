import Mathlib
import Conjectures.SampleCompression.PentagonRate
import Conjectures.SampleCompression.PentagonProperRate

/- The two asymptotic bounds used below are the verified pentagon results
   of minervaowl7. We use independent copies and a freely labelled summand. -/
namespace PentagonVcSeparation

open Finset

def row (i : Fin 10) (x : Fin 5) : Bool :=
  Nat.testBit (![3,6,11,12,13,17,21,22,24,26] i : ℕ) x.val

abbrev Block (n : ℕ) := Fin n × Fin 5
abbrev Space (n e : ℕ) := Block n ⊕ Fin e

def family (n e : ℕ) : Set (Space n e → Bool) :=
  {f | ∀ i : Fin n, (fun x => f (.inl (i,x))) ∈ Set.range row}

def Shatters {X : Type} (H : Set (X → Bool)) (D : Finset X) : Prop :=
  ∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x

def Comp {X : Type} (H : Set (X → Bool)) (p : Bool) (k : ℕ) : Prop :=
  ∃ dec : Finset (X × Bool) → X → Bool,
    (p = true → ∀ T, dec T ∈ H) ∧
    ∀ S : Finset (X × Bool), (∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b) →
      ∃ T : Finset (X × Bool), T ⊆ S ∧ T.card ≤ k ∧
        ∀ x b, (x,b) ∈ S → dec T x = b

def Budget (p : Bool) (n k : ℕ) : Prop :=
  ∃ D : Finset (Block n × Bool) → Block n → Bool,
    (p = true → ∀ T, ∀ i, (fun x => D T (i,x)) ∈ Set.range row) ∧
    ∀ S : Finset (Block n × Bool),
      (∃ h : Fin n → Fin 5 → Bool, (∀ i, h i ∈ Set.range row) ∧
        ∀ i x b, ((i,x),b) ∈ S → h i x = b) →
      ∃ T : Finset (Block n × Bool), T ⊆ S ∧ T.card ≤ k ∧
        ∀ y b, (y,b) ∈ S → D T y = b

def Optimal (p : Bool) (k : ℕ → ℕ) : Prop :=
  ∀ n, Budget p n (k n) ∧ ∀ a, Budget p n a → k n ≤ a

variable {n e k : ℕ}

set_option maxHeartbeats 1800000 in
lemma one_block : ∀ i j : Fin 10,
    (univ.filter fun x => row i x = true ∧ row j x = false).card ≤ 2 := by
  decide +kernel

lemma upper_vc (D : Finset (Space n e)) (hD : Shatters (family n e) D) :
    D.card ≤ 2 * n + e := by
  obtain ⟨f,hf,hf'⟩ := hD (fun _ => true)
  obtain ⟨g,hg,hg'⟩ := hD (fun _ => false)
  let B (i : Fin n) := univ.filter fun x : Fin 5 =>
    f (.inl (i,x)) = true ∧ g (.inl (i,x)) = false
  have hb (i : Fin n) : (B i).card ≤ 2 := by
    obtain ⟨a,ha⟩ := hf i
    obtain ⟨b,hb⟩ := hg i
    have h := one_block a b
    rw [ha,hb] at h
    exact h
  let U := univ.biUnion fun i : Fin n => (B i).image (fun x => (i,x))
  have hs : D ⊆ U.disjSum univ := by
    rintro (⟨i,x⟩ | z) h
    · exact inl_mem_disjSum.mpr (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
        ⟨x,mem_filter.mpr ⟨mem_univ _,hf' _ h,hg' _ h⟩,rfl⟩⟩)
    · exact inr_mem_disjSum.mpr (mem_univ _)
  have hu : U.card ≤ 2 * n := by
    calc
      U.card ≤ ∑ i : Fin n, ((B i).image (fun x => (i,x))).card := card_biUnion_le
      _ ≤ ∑ _i : Fin n, 2 := sum_le_sum fun i _ => card_image_le.trans (hb i)
      _ = 2 * n := by simp [Nat.mul_comm]
  apply (card_le_card hs).trans
  simpa only [card_disjSum,card_univ,Fintype.card_fin] using
    (show (U.disjSum (univ : Finset (Fin e))).card ≤ 2*n + e by
      rw [card_disjSum,card_univ,Fintype.card_fin]; omega)

lemma two_bits : ∀ a b : Bool, ∃ i, row i 0 = a ∧ row i 1 = b := by decide

lemma lower_vc (n e : ℕ) : ∃ D, Shatters (family n e) D ∧ D.card = 2 * n + e := by
  let B : Finset (Fin 5) := {0,1}
  refine ⟨((univ : Finset (Fin n)) ×ˢ B).disjSum univ, ?_, ?_⟩
  · intro f
    choose a ha using fun i : Fin n => two_bits (f (.inl (i,0))) (f (.inl (i,1)))
    refine ⟨Sum.elim (fun z => row (a z.1) z.2) (fun w => f (.inr w)),
      fun i => ⟨a i,rfl⟩, ?_⟩
    rintro (⟨i,x⟩ | z) h
    · have hx := (mem_product.mp (inl_mem_disjSum.mp h)).2
      simp only [B,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (ha i).1
      · exact (ha i).2
    · rfl
  · rw [card_disjSum,card_product,show B.card = 2 by decide]
    simp [Nat.mul_comm]

def liftPt (e : ℕ) (z : Block n × Bool) : Space n e × Bool :=
  (.inl z.1,z.2)

def readBase (S : Finset (Space n e × Bool)) : Finset (Block n × Bool) :=
  univ.filter (fun z => liftPt e z ∈ S)

lemma read_mem {S : Finset (Space n e × Bool)} {z : Block n × Bool} :
    z ∈ readBase S ↔ liftPt e z ∈ S := by simp [readBase]

lemma read_image (e : ℕ) (T : Finset (Block n × Bool)) :
    readBase (T.image (liftPt e)) = T := by
  ext ⟨x,b⟩
  simp [read_mem, mem_image, liftPt]

def extra (n : ℕ) (i : Fin e) : Space n e × Bool := (.inr i,true)

lemma comp_free (h : Budget false n k) (e : ℕ) :
    Comp (family n e) false (k+e) := by
  obtain ⟨d,_,hd⟩ := h
  refine ⟨fun T => Sum.elim (d (readBase T)) (fun i => decide (extra n i ∈ T)),
    by simp, ?_⟩
  rintro S ⟨f,hf,hs⟩
  have hr : ∃ g : Fin n → Fin 5 → Bool, (∀ i, g i ∈ Set.range row) ∧
      ∀ i x b, ((i,x),b) ∈ readBase S → g i x = b :=
    ⟨fun i x => f (.inl (i,x)), hf, fun i x b hz => hs _ _ (read_mem.mp hz)⟩
  obtain ⟨T,ht,hk,hd'⟩ := hd (readBase S) hr
  let U := T.image (liftPt e)
  let V := (univ.image (extra (e := e) n)) ∩ S
  have hu : U ⊆ S := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact read_mem.mp (ht hz)
  have sub : U ∪ V ⊆ S := union_subset hu inter_subset_right
  have hbase : readBase (U ∪ V) = T := by
    have he : readBase (U ∪ V) = readBase U := by
      ext z
      simp [read_mem,V,liftPt,extra]
    exact he.trans (read_image e T)
  have hv : V.card ≤ e := by
    apply (card_le_card (show V ⊆ univ.image (extra (e := e) n) from inter_subset_left)).trans
    exact card_image_le.trans (by simp)
  refine ⟨U ∪ V, sub, (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans hk) hv), ?_⟩
  rintro (x|i) b hb
  · change d (readBase (U ∪ V)) x = b
    rw [hbase]
    exact hd' x b (read_mem.mpr hb)
  · change decide (extra n i ∈ U ∪ V) = b
    cases b
    · apply decide_eq_false
      intro he
      have ht' := hs (.inr i) true (sub he)
      exact Bool.noConfusion ((hs _ _ hb).symm.trans ht')
    · exact decide_eq_true (mem_union_right _ (mem_inter.mpr
        ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,hb⟩))

lemma comp_proper (h : Comp (family n e) true k) : Budget true n k := by
  obtain ⟨d,hp,hd⟩ := h
  refine ⟨fun T x => d (T.image (liftPt e)) (.inl x),
    fun _ T i => hp rfl _ i, ?_⟩
  rintro S ⟨g,hg,hs⟩
  let f : Space n e → Bool := Sum.elim (fun x => g x.1 x.2) (fun _ => false)
  have hf : f ∈ family n e := hg
  have hreal : ∀ x b, (x,b) ∈ S.image (liftPt e) → f x = b := by
    intro x b h
    obtain ⟨⟨⟨i,y⟩,c⟩,hz,eq⟩ := mem_image.mp h
    simp only [liftPt, Prod.mk.injEq] at eq
    rcases eq with ⟨rfl,rfl⟩
    exact hs _ _ _ hz
  obtain ⟨T,ht,hk,hout⟩ := hd _ ⟨f,hf,hreal⟩
  have hsub : readBase T ⊆ S := by
    intro z hz
    rw [← read_image e S]
    exact read_mem.mpr (ht (read_mem.mp hz))
  have he : (readBase T).image (liftPt e) = T := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact read_mem.mp hy
    · intro hz
      obtain ⟨y,_,rfl⟩ := mem_image.mp (ht hz)
      exact mem_image.mpr ⟨y,read_mem.mpr hz,rfl⟩
  have hin : Function.Injective (liftPt (n := n) e) := by
    rintro ⟨x,b⟩ ⟨y,c⟩ eq
    simpa [liftPt] using eq
  have hc : (readBase T).card ≤ k := by
    rw [← card_image_of_injective _ hin,he]
    exact hk
  refine ⟨readBase T,hsub,hc,?_⟩
  intro y b hy
  change d ((readBase T).image (liftPt e)) (.inl y) = b
  rw [he]
  exact hout _ _ (mem_image.mpr ⟨(y,b),hy,rfl⟩)

open Filter Topology

lemma eventual_bounds {u v : ℕ → ℕ} {a b : ℝ}
    (ha : a < 66749 / 100000) (hb : 70159 / 100000 < b)
    (hu : Tendsto (fun n : ℕ => (u n : ℝ) / n) atTop (𝓝 a))
    (hv : Tendsto (fun n : ℕ => (v n : ℝ) / n) atTop (𝓝 b)) :
    ∃ N : ℕ, ∀ n ≥ N, 200000 * (u n + 1) < 66749 * (2*n) ∧
      70159 * (2*n + 1) < 200000 * v n := by
  have hz : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hu' := (hu.add hz).eventually_lt_const
    (show a + 0 < 66749 / 100000 by simpa using ha)
  have hl : Tendsto (fun _ : ℕ => (70159 : ℝ) / 100000) atTop (𝓝 (70159 / 100000)) :=
    tendsto_const_nhds
  have hv' := (hl.add hz).eventually_lt hv (by simpa using hb)
  apply eventually_atTop.mp
  filter_upwards [hu', hv', eventually_gt_atTop 0] with n h1 h2 hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  change (u n : ℝ) / n + 1 / n < 66749 / 100000 at h1
  change (70159 : ℝ) / 100000 + 1 / n < (v n : ℝ) / n at h2
  rw [← add_div, div_lt_iff₀ hp] at h1
  rw [← lt_sub_iff_add_lt, ← sub_div, lt_div_iff₀ hp] at h2
  constructor
  · have hh : (200000 : ℝ) * (u n + 1) < 66749 * (2*(n : ℝ)) := by linarith
    exact_mod_cast hh
  · have hh : (70159 : ℝ) * (2*(n : ℝ) + 1) < 200000 * (v n : ℝ) := by linarith
    exact_mod_cast hh

lemma all_dimensions {u v : ℕ → ℕ} (hu : Optimal false u) (hv : Optimal true v)
    {N : ℕ} (hn : ∀ n ≥ N, 200000 * (u n + 1) < 66749 * (2*n) ∧
      70159 * (2*n + 1) < 200000 * v n) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∃ (X : Type) (_ : Fintype X) (H : Set (X → Bool)),
        Fintype.card X ≤ 3*d ∧ H.Nonempty ∧
        (∀ D, Shatters H D → D.card ≤ d) ∧
        (∃ D, Shatters H D ∧ D.card = d) ∧
        (∃ k : ℕ, Comp H false k ∧ 200000*k < 66749*d) ∧
        (∀ l : ℕ, Comp H true l → 70159*d < 200000*l) := by
  refine ⟨2*N, ?_⟩
  intro d hd
  let n := d / 2
  let e := d - 2 * n
  have h0 : N ≤ n := by unfold n; omega
  have h1 : e ≤ 1 := by unfold e n; omega
  have h2 : 2*n + e = d := by unfold e n; omega
  obtain ⟨ha,hb⟩ := hn n h0
  obtain ⟨D,hD,hd'⟩ := lower_vc n e
  refine ⟨Space n e, inferInstance, family n e, ?_, ?_, ?_, ⟨D,hD,hd'.trans h2⟩, ?_, ?_⟩
  · simp only [Space,Block,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  · exact ⟨Sum.elim (fun z => row 0 z.2) (fun _ => false), fun i => ⟨0, rfl⟩⟩
  · intro S hs
    exact (upper_vc S hs).trans h2.le
  · exact ⟨u n + e, comp_free (hu n).1 e, by omega⟩
  · intro l hl
    have := (hv n).2 l (comp_proper hl)
    omega

end PentagonVcSeparation

open PentagonVcSeparation

theorem Conjectures.SampleCompression.ProperVcGap : (by
  classical
  let shatters (X : Type) (H : Set (X → Bool)) (D : Finset X) : Prop :=
    ∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x
  let comp (X : Type) (H : Set (X → Bool)) (p : Bool) (k : ℕ) : Prop :=
    ∃ dec : Finset (X × Bool) → X → Bool,
      (p = true → ∀ T, dec T ∈ H) ∧
      ∀ S : Finset (X × Bool), (∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b) →
        ∃ T : Finset (X × Bool), T ⊆ S ∧ T.card ≤ k ∧
          ∀ x b, (x,b) ∈ S → dec T x = b
  exact ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∃ (X : Type) (_ : Fintype X) (H : Set (X → Bool)),
      Fintype.card X ≤ 3*d ∧ H.Nonempty ∧
      (∀ D, shatters X H D → D.card ≤ d) ∧
      (∃ D, shatters X H D ∧ D.card = d) ∧
      (∃ k : ℕ, comp X H false k ∧ 200000*k < 66749*d) ∧
      (∀ l : ℕ, comp X H true l → 70159*d < 200000*l)) := by
  obtain ⟨u,hu,a,_,ha,htu⟩ := Conjectures.SampleCompression.PentagonRate
  obtain ⟨v,hv,b,hb,_,htv⟩ := Conjectures.SampleCompression.PentagonProperRate
  obtain ⟨N,hN⟩ := eventual_bounds ha hb htu htv
  exact all_dimensions (u := u) (v := v) hu hv hN
