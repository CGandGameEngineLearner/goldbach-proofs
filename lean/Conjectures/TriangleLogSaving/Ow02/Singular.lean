import Conjectures.TriangleLogSaving.Ow02.Base

namespace OW02
open PairErasure Finset OV01 OV03
open scoped Classical

/- Retain the last reading on the right hand side in the elimination
   from OV03.Old. The first repair separates j and k, so the multiplier
   of that reading is nonzero. -/
private theorem elimination {a b c d e f g h l x y z u : ℝ} (hx : x ≠ 0)
    (hne : e*c ≠ f*b)
    (h₁ : a*x+b*y+c*z = 0) (h₂ : d*x+e*y+f*z = 0)
    (h₃ : g*x+h*y+l*z = 330254320*u) :
    a*(e*l-f*h)+d*(h*c-l*b)+g*(b*f-c*e) = 0 ↔ u = 0 := by
  have eq : (a*(e*l-f*h)+d*(h*c-l*b)+g*(b*f-c*e))*x =
      ((b*f-c*e)*330254320)*u := by
    linear_combination (e*l-f*h)*h₁ + (h*c-l*b)*h₂ + (b*f-c*e)*h₃
  have nd : b*f-c*e ≠ 0 := by
    rw [mul_comm b f,mul_comm c e]
    exact sub_ne_zero.mpr hne.symm
  constructor
  · intro ha
    exact (mul_eq_zero.mp (eq.symm.trans (by rw [ha,zero_mul]))).resolve_left
      (mul_ne_zero nd (by norm_num))
  · intro hu
    exact (mul_eq_zero.mp (eq.trans (by rw [hu,mul_zero]))).resolve_right hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem volume_iff {C E : Finset ℕ} (hc : C ∈ OU02.fixes) (he : E ∈ OU02.fixes)
    {i j k : ℕ} (ht : (i,j,k) ∈ shared) {w v : ℕ → ℝ}
    (hf : ∀ U, U ∈ three (i,j,k) ↔ U ∈ M ∧ obs U w ≠ obs U v)
    (eqC : obs C w = obs C v) : volume C E i j k = 0 ↔ obs E w = obs E v := by
  obtain ⟨h1,hbits⟩ := List.mem_filter.mp ht
  obtain ⟨hi,hj,hk,hij,hjk,_⟩ := mem3.mp (mem_t.mp h1)
  simp only [isCore,Bool.and_eq_true] at hbits
  have fj : j ∈ fam := mem_filter.mpr ⟨hj,hbits.1.2⟩
  have fk : k ∈ fam := mem_filter.mpr ⟨hk,hbits.2⟩
  have out := fix_out hc
  have dbl := fix_double hc
  rw [← OU02.original] at out dbl
  have sep := (OU02.double_iff (fix_sub hc) out).mp dbl j fj k fk hjk.ne
  let d := fun x => w x - v x
  have hd : obs C d = 0 := by
    dsimp only [d]
    rw [obs_minus,sub_eq_zero]
    exact eqC
  have hn : lin d i ≠ 0 := by
    change obs (row i) (fun x => w x - v x) ≠ 0
    rw [obs_minus]
    exact sub_ne_zero.mpr ((hf (row i)).mp (mem_insert_self _ _)).2
  have hs : ∀ u ∈ I, lin d u ≠ 0 → row u ∈ three (i,j,k) := by
    intro u hu hz
    apply (hf _).mpr
    refine ⟨mem_image_of_mem _ hu,?_⟩
    change obs (row u) (fun x => w x - v x) ≠ 0 at hz
    rw [obs_minus] at hz
    exact sub_ne_zero.mp hz
  have sub : ({i,j,k} : Finset ℕ) ⊆ I := by
    simpa [insert_subset_iff] using And.intro hi (And.intro hj hk)
  have restrict (f : ℕ → ℝ) :
      ∑ u ∈ I, f u * lin d u = f i * lin d i + f j * lin d j + f k * lin d k := by
    rw [← sum_subset sub (by
      intro u hu no
      have zero : lin d u = 0 := by
        by_contra hz
        have mem := hs u hu hz
        rw [three,mem_insert,mem_insert,mem_singleton] at mem
        apply no
        rw [mem_insert,mem_insert,mem_singleton]
        exact mem.imp (inj hu hi) (Or.imp (inj hu hj) (inj hu hk))
      rw [zero,mul_zero]),sum_insert (by simp [hij.ne,(hij.trans hjk).ne]),
      sum_pair hjk.ne,← add_assoc]
  have h₁ := relation d (show 171 ∈ checks by decide)
  have h₂ := pairing (fix_sub hc) d
  have h₃ := pairing (fix_sub he) d
  rw [restrict (fun u => (z 171 u : ℝ))] at h₁
  rw [restrict (fun u => (OU02.value C u : ℝ)),hd,mul_zero] at h₂
  rw [restrict (fun u => (OU02.value E u : ℝ))] at h₃
  have hres := elimination hn (by exact_mod_cast sep) h₁ h₂ h₃
  dsimp only [d] at hres
  rw [obs_minus,sub_eq_zero] at hres
  unfold volume
  exact_mod_cast hres

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem sing_bad {C E : Finset ℕ} (hc : C ∈ OU02.fixes) (he : E ∈ OU02.fixes)
    (s : Sing C E) : ¬ unique {C,E} := by
  obtain ⟨⟨i,j,k⟩,ht,vol⟩ := s
  have common_mem : three (i,j,k) ∈ common :=
    mem_image.mpr ⟨(i,j,k),List.mem_toFinset.mpr ht,rfl⟩
  obtain ⟨m,sub⟩ := (old_modes detected hc).mpr common_mem
  obtain ⟨_,w,v,hw,hv,hne,hs,flip⟩ := mem_filter.mp m
  have eqC : obs C w = obs C v :=
    by_contra fun ne => fix_out hc (sub ((flip C).mpr ⟨mem_insert_self _ _,ne⟩))
  have eq : obs E w = obs E v := by
    apply (volume_iff hc he ht ?_ eqC).mp vol
    intro U
    exact ⟨fun hu => ⟨sub hu,((flip U).mp hu).2⟩,
      fun hh => (flip U).mpr ⟨mem_insert_of_mem hh.1,hh.2⟩⟩
  intro uniq
  apply hne
  apply uniq w v hw hv
  intro U hu
  rcases mem_union.mp hu with hm|pair
  · exact hs _ (mem_insert_of_mem hm)
  rw [mem_insert,mem_singleton] at pair
  rcases pair with rfl|rfl
  · exact hs _ (mem_insert_self _ _)
  · rw [eq]

/- With three old changes, a fourth change at a single repair would
   give a forbidden quadruple of bisectors of the positive sum. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem one_mode {C : Finset ℕ} (hc : C ∈ OU02.fixes)
    {w v : ℕ → ℝ} (hw : Pos w) (hv : Pos v) (hne : ¬ ∀ x ∈ D, w x = v x)
    (hs : ∀ U ∈ insert C M, (obs U w)^2 = (obs U v)^2)
    {F : Rows} (hf : ∀ U, U ∈ F ↔ U ∈ M ∧ obs U w ≠ obs U v) (hn : F.card = 3) :
    F ∈ modes C ∧ obs C w = obs C v := by
  have sub : F ⊆ M := fun U hu => ((hf U).mp hu).1
  have out : C ∉ F := fun f => fix_out hc (sub f)
  have eq : obs C w = obs C v := by
    by_contra diff
    have clear := (mem_filter.mp hc).2.2.2.2.1
    rw [OU02.original] at clear
    have bad : insert C F ∈ OU02.quads (insert C M) := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_insert C sub,
        by rw [card_insert_of_notMem out,hn]⟩,
        fun x => w x + v x,fun x hx => add_pos (hw x hx) (hv x hx),?_⟩
      intro U hu
      have both : U ∈ insert C M ∧ obs U w ≠ obs U v := by
        rcases mem_insert.mp hu with rfl|f
        · exact ⟨mem_insert_self _ _,diff⟩
        have h := (hf U).mp f
        exact ⟨mem_insert_of_mem h.1,h.2⟩
      change obs U (fun x => w x + v x) = 0
      rw [obs_plus, (sq_eq_sq_iff_eq_or_eq_neg.mp (hs U both.1)).resolve_left both.2]
      exact neg_add_cancel _
    unfold OU02.free at clear
    rw [clear] at bad
    exact notMem_empty _ bad
  refine ⟨?_,eq⟩
  rw [modes,mem_filter,mem_powersetCard]
  refine ⟨⟨Subset.trans sub (subset_insert _ _),hn⟩,w,v,hw,hv,hne,hs,?_⟩
  intro U
  rw [hf,mem_insert]
  refine ⟨fun p => ⟨Or.inr p.1,p.2⟩,?_⟩
  rintro ⟨rfl|h,n⟩
  · exact (n eq).elim
  · exact ⟨h,n⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem sing_of_three {C E : Finset ℕ} (hc : C ∈ OU02.fixes) (he : E ∈ OU02.fixes)
    {w v : ℕ → ℝ} (hw : Pos w) (hv : Pos v) (hne : ¬ ∀ x ∈ D, w x = v x)
    (hs : ∀ U ∈ M ∪ {C,E}, (obs U w)^2 = (obs U v)^2)
    {F : Rows} (hf : ∀ U, U ∈ F ↔ U ∈ M ∧ obs U w ≠ obs U v)
    (hn : F.card = 3) : Sing C E := by
  obtain ⟨mC,eqC⟩ := one_mode hc hw hv hne (fun U hu => hs U (by
    rcases mem_insert.mp hu with rfl|mu
    · exact mem_union_right _ (mem_insert_self _ _)
    · exact mem_union_left _ mu)) hf hn
  have eqE := (one_mode he hw hv hne (fun U hu => hs U (by
    rcases mem_insert.mp hu with rfl|mu
    · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
    · exact mem_union_left _ mu)) hf hn).2
  have com : F ∈ common := (old_modes detected hc).mp ⟨mC,fun U hu => ((hf U).mp hu).1⟩
  obtain ⟨⟨i,j,k⟩,ht,rfl⟩ := mem_image.mp com
  have ht' := List.mem_toFinset.mp ht
  exact ⟨(i,j,k),ht',(volume_iff hc he ht' hf eqC).mpr eqE⟩

end OW02
