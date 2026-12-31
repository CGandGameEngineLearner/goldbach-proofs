import Conjectures.TriangleLogSaving.Dn03.Defs
import Conjectures.TriangleLogSaving.Dc01

open Finset
open scoped Classical

namespace DN03

private def Occ (rev : Bool) (h x : ℕ) : Prop :=
  ∃ j i, Live rev h j ∧ i < 3 ∧ cell j i = x

private lemma geom {rev : Bool} {h x : ℕ} (hx : Occ rev h x) :
    DC01.Good D x ∧ 20747636910 ≤ x ∧ x < 41495273820 ∧ 82990547640 < x.minFac^3 := by
  obtain ⟨j,i,hj,hi,rfl⟩ := hx
  obtain ⟨hl,hu,_,hc,hs⟩ :=
    (mem_filter.mp hj.1).2 (cell j i) (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  change 82990547640 ≤ 4*cell j i at hl
  change 2*cell j i < 82990547640 at hu
  change 82990547640 < (cell j i).minFac^3 at hc
  refine ⟨⟨by omega,by unfold D; omega,by unfold D; omega,by omega,?_⟩,by omega,by omega,hc⟩
  rintro ⟨y,hy⟩
  rw [← hy,Nat.sqrt_eq'] at hs
  exact hs rfl

/- The least-factor argument is adapted from the proof of DC01.two_factors
   in Conjectures.TriangleLogSaving.Dc01. -/
private lemma visible_factor {rev : Bool} {h x p : ℕ} (hx : Occ rev h x)
    (hc : ¬x.Prime) (hp : p ∈ DC01.ends D x) (hn : p ≠ 0) :
    p.Prime ∧ 4363 ≤ p ∧ ∃ q : ℕ, q.Prime ∧ 4363 ≤ q ∧ x = p*q ∧
      (0 ∈ DC01.ends D x ↔ D < q) := by
  obtain ⟨hg,hl,_,hcube⟩ := geom hx
  have ha := Nat.minFac_prime (show x ≠ 1 by omega)
  have h₀ := Nat.minFac_sq_le_self (show 0 < x by omega) hc
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hq : x.minFac ≤ x / x.minFac :=
    Nat.le_of_mul_le_mul_left (by rw [he, ← pow_two]; exact h₀) ha.pos
  have hmin : 4363 ≤ x.minFac := by
    have hh : 4361 < x.minFac := by
      by_contra! hu
      have := Nat.pow_le_pow_left hu 3
      omega
    rcases ha.eq_two_or_odd with h'|h' <;> omega
  have hb : (x / x.minFac).Prime := by
    by_contra hb
    have h₂ := Nat.minFac_sq_le_self (show 0 < x/x.minFac by omega) hb
    have hs : x.minFac ≤ (x/x.minFac).minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (show x/x.minFac ≠ 1 by omega)).two_le
        ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd x)))
    have h₃ := Nat.mul_le_mul_left x.minFac ((Nat.pow_le_pow_left hs 2).trans h₂)
    rw [he, ← pow_succ'] at h₃
    exact (not_le.mpr hg.2.2.2.1) h₃
  have zero : 0 ∈ DC01.ends D x ↔ D < x / x.minFac := by
    simp only [DC01.ends,mem_insert,mem_singleton]
    split <;> omega
  simp only [DC01.ends,mem_insert,mem_singleton] at hp
  rcases hp with rfl|hp
  · exact ⟨ha,hmin,_,hb,hmin.trans hq,he.symm,zero⟩
  · split at hp
    · rename_i hs
      subst p
      exact ⟨hb,hmin.trans hq,_,ha,hmin,he.symm.trans (Nat.mul_comm _ _),by rw [zero]; omega⟩
    · exact (hn hp).elim

private lemma start_of_chain {rev : Bool} {h x y z p b : ℕ}
    (hx : Occ rev h x) (hy : Occ rev h y) (hz : Occ rev h z)
    (cx : ¬x.Prime) (cy : ¬y.Prime) (cz : ¬z.Prime)
    (hp : p ≠ 0) (hb : b ≠ 0) (ne : y ≠ z)
    (ex : DC01.ends D x = {0,p}) (ey : DC01.ends D y = {p,b})
    (ez : b ∈ DC01.ends D z) :
    ∃ a : ℕ, Start rev h a ∧ cell a 2 = x := by
  obtain ⟨pp,hp₀,w,pw,_,xw,wx⟩ :=
    visible_factor hx cx (show p ∈ DC01.ends D x by simp [ex]) hp
  have hw : D < w := wx.mp (by simp [ex])
  have hw' : 9218586 ≤ w := le_of_lt hw
  have xp := (geom hx).2.2.1
  have hp₁ : p ≤ 4501 := by
    by_contra! hn
    have := Nat.mul_le_mul (show 4502 ≤ p by omega) hw'
    omega
  obtain ⟨a,i,ha,hi,hxi⟩ := hx
  have hi₂ : i = 2 := by
    have hl := Nat.mul_le_mul hp₀ hw'
    have hk : a < 3486784401 := mem_range.mp (mem_filter.mp ha.1).1
    change 20747636910 + 1 + 2*(a + 3486784401*i) = x at hxi
    omega
  subst i
  obtain ⟨gy,yl,_,_⟩ := geom hy
  obtain ⟨_,_,q,pq,_,yq,qy⟩ :=
    visible_factor hy cy (show p ∈ DC01.ends D y by simp [ey]) hp
  have hq₁ : q ≤ D := by
    by_contra! hu
    have hh := qy.mpr hu
    simp only [ey,mem_insert,mem_singleton] at hh
    omega
  have hq₀ : 4600000 < q := by
    by_contra! hu
    have := Nat.mul_le_mul hp₁ hu
    omega
  have hqb : q = b := by
    have hne : q ≠ p := by
      intro h
      exact gy.2.2.2.2 ⟨p,by rw [yq,h,pow_two]⟩
    have hm := ((DC01.ends_dvd gy pq.two_le hq₁).mp
      (show q ∣ y by rw [yq]; exact Nat.dvd_mul_left _ _)).2
    rwa [ey,mem_insert,mem_singleton,or_iff_right hne] at hm
  subst b
  obtain ⟨_,_,v,pv,hv₀,zv,_⟩ := visible_factor hz cz ez hb
  have hv₁ : v ≤ 9021 := by
    by_contra! hv
    have hh := Nat.mul_le_mul (show 4600000 ≤ q by omega) (show 9022 ≤ v by omega)
    have hh' := (geom hz).2.2.1
    omega
  have hvp : v ≠ p := by
    intro h
    apply ne
    rw [yq,zv,h,mul_comm]
  obtain ⟨r,i,hr,hi,hri⟩ := hy
  obtain ⟨l,s,hl,hs,hls⟩ := hz
  exact ⟨a,⟨ha,p,w,r,i,q,l,s,v,hp₀,hp₁,pp,hw,pw,hxi.trans xw,
    hr,hi,hri.trans yq,hq₀,hq₁,pq,hl,hs,hls.trans zv,hv₀,hv₁,pv,hvp⟩,hxi⟩

/- Apply the three-row condition in both directions along the very same
   edge-disjoint odd trail. The first and last rows are distinct, and each
   has to occupy the third slot in its column. -/
private lemma no_balance {rev : Bool} {h t : ℕ} {B : Finset ℕ}
    (chk : Check) (hh : h < k) (ht : 0 < t)
    (live : ∀ x ∈ B, Occ rev h x) (comp : ∀ x ∈ B, ¬x.Prime)
    (bal : DC01.Balance B (DC01.ends D) t) : False := by
  have hc : ∀ x ∈ B, (DC01.ends D x).card = 2 :=
    fun x hx => DC01.ends_card (geom (live x hx)).1 (comp x hx)
  obtain ⟨length,vert,edge,hpath,hinj⟩ := DC01.forward hc bal
  obtain ⟨h0,hend,hint,hstep⟩ := hpath 0 ht
  let n := 2 * length 0
  let v := vert 0
  let e := edge 0
  change v 0 = 0 at h0
  change v (n+1) = 0 at hend
  change ∀ i ∈ Icc 1 n, v i ≠ 0 at hint
  change ∀ i < n+1, e i ∈ B ∧ v i ≠ v (i+1) ∧
    DC01.ends D (e i) = {v i,v (i+1)} at hstep
  have hi {i j : ℕ} (ii : i ≤ n) (jj : j ≤ n) (ij : i ≠ j) : e i ≠ e j := by
    intro he
    have h := hinj (x₁ := (0,i)) (x₂ := (0,j))
      ⟨ht,Nat.lt_succ_of_le ii⟩ ⟨ht,Nat.lt_succ_of_le jj⟩ he
    exact ij (congrArg Prod.snd h)
  obtain ⟨x₀,v₀,r₀⟩ := hstep 0 (by omega)
  have hlen : 2 ≤ n := by
    by_contra! small
    have hn : n = 0 := by unfold n at *; omega
    rw [hn] at hend
    exact v₀ (h0.trans hend.symm)
  obtain ⟨x₁,_,r₁⟩ := hstep 1 (by omega)
  obtain ⟨x₂,_,r₂⟩ := hstep 2 (by omega)
  obtain ⟨a,ha,ea⟩ := start_of_chain (live _ x₀) (live _ x₁) (live _ x₂)
    (comp _ x₀) (comp _ x₁) (comp _ x₂)
    (hint 1 (mem_Icc.mpr (by omega))) (hint 2 (mem_Icc.mpr (by omega)))
    (hi (by omega) (by omega) (by decide)) (by rw [r₀,h0]) r₁ (by simp [r₂])
  obtain ⟨y₀,_,s₀⟩ := hstep n (by omega)
  obtain ⟨y₁,_,s₁⟩ := hstep (n-1) (by omega)
  obtain ⟨y₂,_,s₂⟩ := hstep (n-2) (by omega)
  obtain ⟨b,hb,eb⟩ := start_of_chain (live _ y₀) (live _ y₁) (live _ y₂)
    (comp _ y₀) (comp _ y₁) (comp _ y₂)
    (hint n (mem_Icc.mpr (by omega))) (hint (n-1) (mem_Icc.mpr (by omega)))
    (hi (by omega) (by omega) (by omega))
    (by rw [s₀,hend,pair_comm])
    (by rw [s₁,show n-1+1=n by omega,pair_comm])
    (by simp [s₂,show n-2+1=n-1 by omega])
  have he := chk rev h hh a b ha hb
  exact hi (i := 0) (j := n) (by omega) le_rfl (by omega)
    (ea.symm.trans ((congrArg (fun j => cell j 2) he).trans eb))

private lemma cut (S T : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (S \ T).filter P = S.filter P \ T.filter P := by
  ext x
  simp only [mem_filter,mem_sdiff]
  tauto

private def composites (X : Finset ℕ) := X.filter fun x => ¬x.Prime

private lemma degree {rev : Bool} {h p : ℕ} (X : Finset ℕ)
    (hx : ∀ x ∈ X, Occ rev h x) (hp : p ≠ 0) :
    DC01.deg (DC01.ends D) (composites X) p =
    if 2 ≤ p ∧ p ≤ D then (X.filter (p ∣ ·)).card else 0 := by
  unfold DC01.deg
  split
  · rename_i hb
    congr 1
    ext x
    simp only [composites,mem_filter,and_assoc]
    exact and_congr_right fun hm => (DC01.ends_dvd (geom (hx x hm)).1 hb.1 hb.2).symm
  · rename_i hb
    apply card_eq_zero.mpr
    apply filter_false_of_mem
    intro x hm he
    obtain ⟨hm,hc⟩ := mem_filter.mp hm
    exact hb (DC01.ends_range (geom (hx x hm)).1 hc he hp)

private lemma rows_equal {rev : Bool} {h : ℕ} (chk : Check) (hh : h < k)
    (S T : Finset ℕ) (hs : ∀ x ∈ S \ T, Occ rev h x) (ht : ∀ x ∈ T \ S, Occ rev h x)
    (same : ∀ d ∈ Icc 1 D, (S.filter (d ∣ ·)).card = (T.filter (d ∣ ·)).card) :
    (S.filter Nat.Prime).card = (T.filter Nat.Prime).card := by
  let C := composites (S \ T)
  let E := composites (T \ S)
  have card : (S \ T).card = (T \ S).card := by
    apply card_sdiff_eq_card_sdiff_iff.mpr
    simpa using same 1 (mem_Icc.mpr ⟨le_rfl,by decide⟩)
  have eq : ∀ p : ℕ, p ≠ 0 → DC01.deg (DC01.ends D) C p = DC01.deg (DC01.ends D) E p := by
    intro p hp
    unfold C E
    rw [degree _ hs hp,degree _ ht hp]
    split
    · rename_i hb
      rw [cut,cut]
      exact card_sdiff_eq_card_sdiff_iff.mpr (same p (mem_Icc.mpr ⟨by omega,hb.2⟩))
    · rfl
  have disj : Disjoint C E := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_sdiff.mp (mem_filter.mp hy).1).1
  have live : ∀ x ∈ C ∪ E, Occ rev h x := by
    intro x hx
    rcases mem_union.mp hx with a|a
    · exact hs x (mem_filter.mp a).1
    · exact ht x (mem_filter.mp a).1
  have comp : ∀ x ∈ C ∪ E, ¬x.Prime := by
    intro x hx
    rcases mem_union.mp hx with a|a <;> exact (mem_filter.mp a).2
  have count : C.card = E.card := by
    rcases lt_trichotomy C.card E.card with hc|hc|hc
    · exact (no_balance chk hh (Nat.sub_pos_of_lt hc) live comp
        ⟨E,C,subset_union_right,subset_union_left,disj.symm,by omega,fun p hp => (eq p hp).symm⟩).elim
    · exact hc
    · exact (no_balance chk hh (Nat.sub_pos_of_lt hc) live comp
        ⟨C,E,subset_union_left,subset_union_right,disj,by omega,eq⟩).elim
  have cs := card_filter_add_card_filter_not (s := S \ T) Nat.Prime
  have ct := card_filter_add_card_filter_not (s := T \ S) Nat.Prime
  unfold C E composites at count
  apply card_sdiff_eq_card_sdiff_iff.mp
  rw [← cut,← cut]
  omega

lemma reduction (chk : Check) : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → same S T →
let U := (S \ T) ∪ (T \ S)
(∃ h ∈ Finset.range k,
  (∀ j ∈ U, ∃ b ∈ A, b ≠ j ∧ ((j+h) % k = b ∨ (b+h) % k = j)) ∨
  (∀ j ∈ U, ∃ b ∈ A, b ≠ j ∧ (b+j) % k = h)) → G S = G T) := by
  intro N' k' col' A' rows same G S T hs ht eq U hm
  change S ⊆ A at hs
  change T ⊆ A at ht
  obtain ⟨h,hh,hp⟩ := hm
  have hu : U ⊆ A := by
    intro j hj
    rcases mem_union.mp hj with hc|hc
    · exact hs (mem_sdiff.mp hc).1
    · exact ht (mem_sdiff.mp hc).1
  have hr : ∃ rev : Bool, ∀ j ∈ U, Live rev h j := by
    rcases hp with hp|hp
    · exact ⟨false,fun j hj => ⟨hu hj,hp j hj⟩⟩
    · exact ⟨true,fun j hj => ⟨hu hj,hp j hj⟩⟩
  obtain ⟨rev,hrev⟩ := hr
  refine rows_equal (rev := rev) chk (mem_range.mp hh) (rows S) (rows T) ?_ ?_ eq
  · intro x hx
    obtain ⟨hx,hnot⟩ := mem_sdiff.mp hx
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
    have hn : j ∉ T := fun hj' => hnot (mem_biUnion.mpr ⟨j,hj',hxj⟩)
    have hl := hrev j (mem_union.mpr (.inl (mem_sdiff.mpr ⟨hj,hn⟩)))
    obtain ⟨i,hi,he⟩ := mem_image.mp hxj
    exact ⟨j,i,hl,mem_range.mp hi,he⟩
  · intro x hx
    obtain ⟨hx,hnot⟩ := mem_sdiff.mp hx
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
    have hn : j ∉ S := fun hj' => hnot (mem_biUnion.mpr ⟨j,hj',hxj⟩)
    have hl := hrev j (mem_union.mpr (.inr (mem_sdiff.mpr ⟨hj,hn⟩)))
    obtain ⟨i,hi,he⟩ := mem_image.mp hxj
    exact ⟨j,i,hl,mem_range.mp hi,he⟩

end DN03
