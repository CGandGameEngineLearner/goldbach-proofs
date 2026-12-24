import Mathlib
import Conjectures.ListEdgeColouring.BkwPlanarEulerDischargingTwelve.PlaneLoad
import Conjectures.ListEdgeColouring.BkwTelescopingMadPlanarAndSparseTheorem

/-!
A shorter capacity sum for list edge coloring.

The layer argument builds on Borodin, Kostochka and Woodall, List Edge
and List Total Colourings of Multigraphs, JCTB 71 (1997), Section 5.
https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf

At the density step we apply the strict hereditary inequality to the
edges remaining after deleting every vertex of degree below ceil(M/2).
A deleted vertex now demands its degree instead of M minus its degree.
All these demands can be supplied using just the upper layers, saving
an entire triangle in the price.

We reuse the public local list theorem, LayerCounting.creditSum from
the full BKW layer formalization, and the incidence, overload and
extension lemmas in the approved planar and series-parallel proofs.
-/

open Finset ThinGraph TwoDensity
namespace ClippedLayers

def price (h M d k : ℕ) := ∑ i ∈ Ico h M, (i + d - k - 1)

def demand (h M d : ℕ) := ∑ i ∈ Ico h M, if d ≤ i then 1 else 0

variable {h M d Δ k : ℕ}

/-- A positive term supplies at least the full step from d to Δ. -/
theorem price_step (bd : d ≤ Δ) (p : 0 < price h M d k) :
    price h M d k + (Δ - d) ≤ price h M Δ k := by
  have some : ∃ i ∈ Ico h M, 0 < i + d - k - 1 := by
    by_contra! z
    have eq : price h M d k = 0 := sum_eq_zero fun i mi => Nat.eq_zero_of_le_zero (z i mi)
    omega
  obtain ⟨i,mi,hi⟩ := some
  let f := fun x j : ℕ => j + x - k - 1
  have rest : ∑ j ∈ (Ico h M).erase i, f d j ≤ ∑ j ∈ (Ico h M).erase i, f Δ j :=
    sum_le_sum fun j _ => by unfold f; omega
  change (∑ j ∈ Ico h M, f d j) + _ ≤ ∑ j ∈ Ico h M, f Δ j
  rw [← add_sum_erase _ (f d) mi,← add_sum_erase _ (f Δ) mi]
  dsimp only [f] at rest ⊢
  omega

theorem price_top (hm : h ≤ M) (dk : Δ ≤ k)
    (budget : M + Nat.choose (Δ + M - k - 1) 2 ≤ Δ + Nat.choose (Δ + h - k - 1) 2) :
    M + price h M Δ k ≤ Δ := by
  have parts := sum_range_add_sum_Ico (fun i => i + Δ - k - 1) hm
  rw [LayerCounting.creditSum _ _ _ dk,LayerCounting.creditSum _ _ _ dk,
    Nat.add_comm h Δ,Nat.add_comm M Δ] at parts
  unfold price
  omega

theorem demand_eq : demand h M d = M - max h d := by
  have eq : (Ico h M).filter (fun i => d ≤ i) = Ico (max h d) M := by
    ext i
    simp only [mem_filter,mem_Ico,max_le_iff]
    tauto
  unfold demand
  rw [← card_filter,eq,Nat.card_Ico]

theorem account (half : h = (M + 1) / 2) (bd : d ≤ Δ)
    (top : M + price h M Δ k ≤ Δ) :
    M + 2 * (if d < h then d else 0) + price h M d k ≤
      d + (if d < h then M else 0) + demand h M d := by
  rw [demand_eq]
  rcases Nat.eq_zero_or_pos (price h M d k) with eq | pos
  · split_ifs <;> omega
  have := price_step bd pos
  split_ifs <;> omega


variable {V E : Type} {D : E → Sym2 V} {S : Finset E} {L : E → Finset ℕ}
    [DecidableEq V] {U : Finset V}

def Below (D : E → Sym2 V) (S : Finset E) (M : ℕ) :=
  ∀ T ⊆ S, T.Nonempty → 2 * #T < M * #(live D T)

theorem separated (hv : Heavy D S k) (hk : 2 * M - 3 ≤ k)
    (lo : ∀ x ∈ U, deg D S x < M) : Separated D S U := by
  intro x y r mx my
  have := hv r
  have := lo x mx
  have := lo y my
  omega

/-- Use the density of the graph after the deletion. The surviving
vertex set can be nonempty even when there are no remaining edges. -/
theorem reduced (lp : Loopless D) (ns : S.Nonempty) (hv : Heavy D S k)
    (hm : 3 ≤ M) (hk : 2 * M - 3 ≤ k) (mh : h ≤ M) (mad : Below D S M) :
    (∑ x ∈ live D S, deg D S x) +
      (∑ x ∈ live D S, if deg D S x < h then M else 0) <
    M * #(live D S) + 2 * (∑ x ∈ live D S, if deg D S x < h then deg D S x else 0) := by
  classical
  let W := live D S
  let Z := W.filter fun x => deg D S x < h
  let F := Fan D S Z
  have sep := separated hv hk (U := Z)
    (fun _ mx => lt_of_lt_of_le (mem_filter.mp mx).2 mh)
  have proper : Z ⊂ W := by
    obtain ⟨e,me⟩ := ns
    obtain ⟨x,y,eq⟩ := pair (D e)
    have r := (Edge.mk me eq).link
    refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ?_
    by_cases m : x ∈ Z
    · exact ⟨y,r.rev.live_left,sep r m⟩
    exact ⟨x,r.live_left,m⟩
  have sub : live D (S \ F) ⊆ W \ Z := by
    intro x mx
    refine mem_sdiff.mpr ⟨live_sub D sdiff_subset mx,?_⟩
    obtain ⟨e,me,ex⟩ := in_live.mp mx
    exact fun z => (mem_sdiff.mp me).2 (in_fan.mpr ⟨(mem_sdiff.mp me).1,x,z,ex⟩)
  have small : 2 * #(S \ F) < M * #(W \ Z) := by
    rcases (S \ F).eq_empty_or_nonempty with empty | ne
    · rw [empty,card_empty,mul_zero]
      exact Nat.mul_pos (by omega) (card_pos.mpr (sdiff_nonempty.mpr proper.2))
    exact (mad _ sdiff_subset ne).trans_le (Nat.mul_le_mul_left _ (card_le_card sub))
  have edges := card_sdiff_add_card_eq_card (show F ⊆ S from fan_sub)
  have slots := congrArg (M * ·) (card_sdiff_add_card_eq_card proper.1)
  rw [Nat.mul_add] at slots
  rw [hand lp,← sum_filter,← sum_filter,sum_const,smul_eq_mul,← sep.count]
  change 2 * #S + #Z * M < M * #W + 2 * #F
  rw [Nat.mul_comm _ M]
  omega

variable [DecidableEq E]

theorem enough (hl : Supply S L k) (bd : ∀ x, deg D S x ≤ k)
    {i : ℕ} (low : ∀ x ∈ U, deg D S x ≤ i)
    (excess : ∀ ⦃x y⦄, Link D S x y → x ∈ U →
      i + deg D S y - k - 1 < deg D (Fan D S U) y)
    (c : E → ℕ) {x y : V} {e : E} (he : Edge D S x y e) (mx : x ∈ U) :
    max (deg D (Fan D S U) x) (deg D (Fan D S U) y) ≤
      (pool D (S \ Fan D S U) L c e).card := by
  have clear : star D (S \ Fan D S U) x = ∅ := by
    apply star_clear
    intro g mg
    obtain ⟨me,ex⟩ := in_star.mp mg
    exact in_fan.mpr ⟨me,x,mx,ex⟩
  have splitY : star D (S \ Fan D S U) y = star D S y \ star D (Fan D S U) y := by
    ext g
    simp only [in_star,mem_sdiff]
    tauto
  have eq : deg D (S \ Fan D S U) y + deg D (Fan D S U) y = deg D S y := by
    unfold deg
    rw [splitY, card_sdiff_add_card_eq_card (star_sub fan_sub _ _)]
  have dx : deg D (Fan D S U) x = deg D S x := congrArg card (fan_full mx)
  have := excess he.link mx
  have := low x mx
  have := bd y
  apply he.spare c hl
  rw [clear,card_empty,dx]
  change 0 + deg D (S \ Fan D S U) y + _ ≤ k
  omega


theorem layer (m : Minimal D S L) (hl : Supply S L k) (bkw : LocalLists D)
    (hk : 2 * M - 3 ≤ k) (bd : ∀ x, deg D S x ≤ k) {i : ℕ} (hi : i < M) :
    (∑ x ∈ live D S, if deg D S x ≤ i then 1 else 0) ≤
      ∑ y ∈ live D S, (i + deg D S y - k - 1) := by
  rw [← card_filter]
  by_contra! bad
  obtain ⟨U,su,nu,ex⟩ := overload_core D S (fun y => i + deg D S y - k - 1)
    (fun _ _ e _ => e.rev.live_left) bad
  have lo : ∀ x ∈ U, deg D S x ≤ i := fun _ mx => (mem_filter.mp (su mx)).2
  have sep := separated (m.heavy hl) hk (U := U) (fun x mx => lt_of_le_of_lt (lo x mx) hi)
  obtain ⟨x,mx⟩ := nu
  obtain ⟨a,ma,xa⟩ := in_live.mp (mem_filter.mp (su mx)).1
  have fa : a ∈ Fan D S U := in_fan.mpr ⟨ma,x,mx,xa⟩
  obtain ⟨c,p⟩ := m.2 (remove_strict ma fa)
  have fill : Sol D (Fan D S U) (pool D (S \ Fan D S U) L c) := by
    apply bkw _ _ sep.bip
    intro e me u v eq
    obtain ⟨se,w,mw,we⟩ := in_fan.mp me
    have he : Edge D S u v e := ⟨se,eq⟩
    rw [eq,Sym2.mem_iff] at we
    rcases we with rfl | rfl
    · exact enough hl bd lo ex c he mw
    rw [max_comm]
    exact enough hl bd lo ex c he.flip mw
  obtain ⟨d,q⟩ := fill
  exact m.1 (patch p q)

theorem total (m : Minimal D S L) (hl : Supply S L k) (bkw : LocalLists D)
    (hk : 2 * M - 3 ≤ k) (bd : ∀ x, deg D S x ≤ k) (h : ℕ) :
    (∑ x ∈ live D S, demand h M (deg D S x)) ≤
      ∑ x ∈ live D S, price h M (deg D S x) k := by
  unfold demand price
  rw [sum_comm]
  rw [sum_comm (s := live D S)]
  exact sum_le_sum fun i mi => layer m hl bkw hk bd (mem_Ico.mp mi).2

theorem criterion (lp : Loopless D) (bkw : LocalLists D) (hm : 3 ≤ M)
    (dk : Δ ≤ k) (hk : 2 * M - 3 ≤ k)
    (top : M + price ((M+1)/2) M Δ k ≤ Δ)
    (bd : ∀ x, deg D S x ≤ Δ) (mad : Below D S M) (hl : Supply S L k) :
    Sol D S L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_contra bad
    have m : Minimal D S L := by
      refine ⟨bad,?_⟩
      intro T su
      exact ih _ su (fun x => (card_le_card (star_sub su.1 D x)).trans (bd x))
        (fun R sub => mad R (sub.trans su.1)) (hl.sub su.1)
    have ns : S.Nonempty := by
      by_contra! empty
      subst S
      exact bad ⟨fun _ => 0,by constructor <;> simp [Proper]⟩
    let h := (M + 1)/2
    have low := reduced lp ns (m.heavy hl) hm hk (h := h) (by dsimp [h]; omega) mad
    have high := total m hl bkw hk (fun x => (bd x).trans dk) h
    have weights := sum_le_sum (s := live D S) (fun x _ =>
      account (h := h) rfl (bd x) top)
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at weights
    rw [Nat.mul_comm _ M] at weights
    omega

end ClippedLayers


theorem Conjectures.ListEdgeColouring.TruncatedMadLayers : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V)
    (S : Finset E) (L : E → Finset ℕ) (M Δ k : ℕ),
    let h := (M + 1) / 2
    let B := fun t : ℕ => Nat.choose (Δ + t - k - 1) 2
    let vertices := fun T : Finset E => T.biUnion fun e => (ends e).toFinset
    (∀ e, ¬ (ends e).IsDiag) →
    3 ≤ M → M ≤ Δ → Δ ≤ k → 2 * M - 3 ≤ k → M + B M ≤ Δ + B h →
    (∀ x : V, (S.filter fun e => x ∈ ends e).card ≤ Δ) →
    (∀ T ⊆ S, T.Nonempty → 2 * T.card < M * (vertices T).card) →
    (∀ e ∈ S, k ≤ (L e).card) →
    ∃ c : E → ℕ, (∀ e ∈ S, c e ∈ L e) ∧
      ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (∃ x : V, x ∈ ends e ∧ x ∈ ends f) → c e ≠ c f) := by
  classical
  intro V E _ ends S L M Δ k h B vertices lp hm _md dk hk budget bd mad hl
  have bkw : LocalLists ends := by
    intro T J bi degs
    obtain ⟨c,p,f⟩ :=
      Conjectures.ListEdgeColouring.BkwBipartiteLocalDegreeList V E ends lp T J bi degs
    exact ⟨c,p,f⟩
  have top := ClippedLayers.price_top (M := M) (Δ := Δ) (h := h)
    (by dsimp [h]; omega) dk budget
  obtain ⟨c,q⟩ := ClippedLayers.criterion (S := S) (L := L) lp bkw hm dk hk top bd mad hl
  exact ⟨c,q.fits,fun e me f mf ne r => q.proper e me f mf ⟨ne,r⟩⟩
