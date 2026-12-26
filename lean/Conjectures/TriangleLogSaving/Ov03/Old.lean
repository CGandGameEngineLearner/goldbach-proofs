import Conjectures.TriangleLogSaving.Ov03.Pairing
import Conjectures.TriangleLogSaving.Ov01.Suff
import Conjectures.TriangleLogSaving.Ov01.Exclude
import Conjectures.TriangleLogSaving.Ov01.Sorted

namespace OV03
open PairErasure Finset OV01
open scoped Classical

def minor (C : Finset ℕ) (i j k : ℕ) : ℤ :=
  z 171 i * (z 172 j * OU02.value C k - z 172 k * OU02.value C j) +
  z 172 i * (OU02.value C j * z 171 k - OU02.value C k * z 171 j) +
  OU02.value C i * (z 171 j * z 172 k - z 171 k * z 172 j)

/- Eliminate two of the three changed coordinates, as in OV01.Necessary,
   with the repair reading as the third row of the determinant. -/
private theorem dependent {a b c d e f g h l x y z : ℝ} (hx : x ≠ 0)
    (h₁ : a*x+b*y+c*z = 0) (h₂ : d*x+e*y+f*z = 0) (h₃ : g*x+h*y+l*z = 0) :
    a*(e*l-f*h)+d*(h*c-l*b)+g*(b*f-c*e) = 0 := by
  apply (mul_eq_zero.mp (show (a*(e*l-f*h)+d*(h*c-l*b)+g*(b*f-c*e))*x = 0 from ?_)).resolve_right hx
  linear_combination (e*l-f*h)*h₁ + (h*c-l*b)*h₂ + (b*f-c*e)*h₃

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem minor_zero {C : Finset ℕ} (hc : C ⊆ D)
    {i j k : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hij : i < j) (hjk : j < k)
    (d : ℕ → ℝ) (hd : obs C d = 0) (hn : lin d i ≠ 0)
    (hs : ∀ u ∈ I, lin d u ≠ 0 → row u ∈ three (i,j,k)) : minor C i j k = 0 := by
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
  have h₂ := relation d (show 172 ∈ checks by decide)
  have h₃ := pairing hc d
  rw [restrict (fun u => (z 171 u : ℝ))] at h₁
  rw [restrict (fun u => (z 172 u : ℝ))] at h₂
  rw [restrict (fun u => (OU02.value C u : ℝ)),hd,mul_zero] at h₃
  unfold minor
  exact_mod_cast dependent hn h₁ h₂ h₃

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem old_only {C : Finset ℕ} (hc : C ∈ OU02.fixes) {F : Rows}
    (hf : F ∈ modes C) (h : F ⊆ M) :
    ∃ t ∈ triplets, minor C t.1 t.2.1 t.2.2 = 0 ∧ F = three t := by
  obtain ⟨hcard,w,v,hw,hv,hne,hs,hflip⟩ := mem_filter.mp hf
  obtain ⟨i,hi,j,hj,k,hk,hij,hjk,rfl⟩ := split3 h (mem_powersetCard.mp hcard).2
  have old : Exact (three (i,j,k)) := by
    refine ⟨w,v,hw,hv,hne,fun U hu => hs U (mem_insert_of_mem hu),?_⟩
    intro U
    refine ⟨fun hu => ⟨h hu,((hflip U).mp hu).2⟩,?_⟩
    exact fun hh => (hflip U).mpr ⟨mem_insert_of_mem hh.1,hh.2⟩
  refine ⟨(i,j,k),only3 hi hj hk hij hjk old,?_,rfl⟩
  apply minor_zero (fix_sub hc) hi hj hk hij hjk (fun x => w x - v x)
  · rw [obs_minus,sub_eq_zero]
    exact by_contra fun ne => fix_out hc (h ((hflip C).mpr ⟨mem_insert_self _ _,ne⟩))
  · change obs (row i) (fun x => w x - v x) ≠ 0
    rw [obs_minus]
    exact sub_ne_zero.mpr ((hflip (row i)).mp (mem_insert_self _ _)).2
  · intro u hu hn
    apply (hflip _).mpr
    refine ⟨mem_insert_of_mem (mem_image_of_mem _ hu),?_⟩
    change obs (row u) (fun x => w x - v x) ≠ 0 at hn
    rw [obs_minus] at hn
    exact sub_ne_zero.mp hn

/- Use a centered pair as in OV01.Suff. The direction vanishes on
   the added measurement, so the construction preserves that reading. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem old_gives {C : Finset ℕ} (hc : C ∈ OU02.fixes) {i j k : ℕ}
    (h : (i,j,k) ∈ triplets) (ha : certified i j k)
    (hi : i ∈ fam) (hj : j ∈ fam) (hk : k ∈ fam) : three (i,j,k) ∈ modes C := by
  obtain ⟨sub,card,_⟩ := gives3 h ha
  obtain ⟨ii,jj,kk,ij,jk,_⟩ := mem3.mp h
  obtain ⟨d,hdC,hd⟩ := repaired_dir hc hi hj hk ij jk
  obtain ⟨m,dom,a,b,c⟩ := center_three (center3_bits ii jj kk ha.2.2.2) d
  let w (x : ℕ) := m x + d x
  let v (x : ℕ) := m x - d x
  have changed (U : Finset ℕ) (hu : U ∈ insert C M) :
      obs U w ≠ obs U v ↔ U ∈ three (i,j,k) := by
    have diff : obs U w ≠ obs U v ↔ obs U d ≠ 0 := by
      unfold w v
      rw [obs_plus,obs_minus]
      constructor
      · intro ne eq
        apply ne
        rw [eq,add_zero,sub_zero]
      · intro ne eq
        exact ne (by linarith only [eq])
    rw [diff]
    rcases mem_insert.mp hu with rfl|hu
    · exact iff_of_false (not_not.mpr hdC) (fun f => fix_out hc (sub f))
    obtain ⟨u,ui,rfl⟩ := mem_image.mp hu
    have same {a : ℕ} (hm : a ∈ I) : row u = row a ↔ u = a := ⟨inj ui hm,congrArg row⟩
    change lin d u ≠ 0 ↔ _
    rw [hd u ui,three,mem_insert,mem_insert,mem_singleton,same ii,same jj,same kk]
  have sub' : three (i,j,k) ⊆ insert C M := Subset.trans sub (subset_insert _ _)
  rw [modes,mem_filter,mem_powersetCard]
  refine ⟨⟨sub',card⟩,w,v,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact neg_lt_iff_pos_add'.mp (abs_lt.mp (dom x hx)).1
  · intro x hx
    exact sub_pos.mpr (abs_lt.mp (dom x hx)).2
  · intro he
    have fi : row i ∈ three (i,j,k) := mem_insert_self _ _
    apply (changed _ (sub' fi)).mpr fi
    unfold obs
    exact sum_congr rfl fun x hx => by rw [he x hx]
  · intro U hu
    by_cases f : U ∈ three (i,j,k)
    · have z0 : obs U m = 0 := by
        rw [three,mem_insert,mem_insert,mem_singleton] at f
        rcases f with rfl|rfl|rfl
        · exact a
        · exact b
        · exact c
      unfold w v
      rw [obs_plus,obs_minus,z0]
      ring
    · rw [not_ne_iff.mp (mt (changed U hu).mp f)]
  · intro U
    exact ⟨fun f => ⟨sub' f,(changed U (sub' f)).mpr f⟩,fun e => (changed U e.1).mp e.2⟩

end OV03
