import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.WordPath

namespace SFP
noncomputable section
open Filter Topology Finset Polynomial SurfaceCore SurfaceCore.Cfg Chart
namespace Frame
variable (A : Frame)

def IntegerK (c : A.K) := ∃ z : A.I → ℤ, algebraMap A.K A.R c = A.familyZ z

lemma sign_up {d : A.R} (h : d=1 ∨ d= -1) :
    ∃ e : A.K, (e=1 ∨ e= -1) ∧ algebraMap A.K A.R e = d := by
  rcases h with rfl|rfl
  · exact ⟨1,Or.inl rfl,map_one _⟩
  exact ⟨-1,Or.inr rfl,by simp⟩

lemma base_down {p : ℤ[X]} {P : A.K[X]} (hp : p.Monic)
    (h : baseP A.R p ∣ A.embedP P) : baseP A.K p ∣ P := by
  have h1 : (baseP A.K p).Monic := hp.map _
  apply (Polynomial.map_dvd_map _ (algebraMap A.K A.R).injective h1).mp
  rw [← A.embedP_map,← A.embedP_map,A.embedP_base]
  exact h

lemma embed_C (x : A.K) : A.embedP (C x) = C (algebraMap A.K A.R x) := by
  rw [A.embedP_map,Polynomial.map_C]

variable {G : Cfg} {w : A.I → List (Fin 3)} {B : WMat A.K}

lemma down_diag (hg : G.Ok (fun _ => True)) (h : Diag G (A.embedP.mapMatrix B)) : Diag G B := by
  intro i
  obtain ⟨s,hs,he⟩ := h i
  obtain ⟨s',hs',hs''⟩ := A.sign_up hs
  refine ⟨s',hs',fun r => A.base_down hg.F_monic ?_⟩
  rw [map_sub,apply_ite A.embedP,embed_C,hs'',map_zero]
  exact he r

lemma down_column (hg : G.Ok (fun _ => True)) (j l d : A.K) (hd : d=1 ∨ d= -1)
    (h : Column G (A.embedP.mapMatrix B) (algebraMap A.K A.R j) (algebraMap A.K A.R l)
      (algebraMap A.K A.R d)) : Column G B j l d := by
  refine ⟨hd,?_,?_,?_⟩
  · rw [← map_pow]
    apply A.base_down (hg.F_monic.pow 2)
    rw [map_pow,map_sub,map_mul,A.embed_C,A.embedP_base]
    exact h.first
  · rw [← map_pow]
    apply A.base_down (hg.F_monic.pow 2)
    rw [map_pow,map_sub,map_mul,A.embed_C,A.embedP_base]
    exact h.second
  rw [← map_pow]
  apply A.base_down (hg.F_monic.pow 2)
  rw [map_pow,map_sub,A.embed_C]
  exact h.third

lemma small_coeff {D : ℕ} {c : ℤ} {p : List (Fin 3) → ℤ[X]} (hw : A.boundedWord w)
    (m : ℕ) (hb : ∀ w : List (Fin 3), Bnd D (c*(1+(w.length:ℤ))^m) (p w)) (d : ℕ) :
    A.B (A.z (fun i => (p (w i)).coeff d)) := by
  apply A.b_mono (g:=fun i => c*(1+((w i).length:ℤ))^m) (fun i => (hb _).2 d)
  have h := A.bmul (A.bc c) (A.bpow (A.badd A.b1 (A.b_word hw)) m)
  rw [A.zcast c] at h
  exact h

lemma pathK (G : Cfg) (hg : G.Ok (fun _ => True)) (w : A.I → List (Fin 3)) (hw : A.boundedWord w) :
    ∃ B : WMat A.K, A.Tracks G w (A.embedP.mapMatrix B) ∧ Diag G B ∧
      ∃ j l d, Column G B j l d ∧ A.IntegerK j ∧ A.IntegerK l := by
  have h (r s : Fin 3) : ∃ Q : A.K[X], ∃ (D : ℕ) (p : A.I → ℤ[X]), A.Along p (A.embedP Q) ∧
      (∀ i, (p i).natDegree ≤ D) ∧ ∀ i, G.F^G.m ∣ wordMat G (w i) r s - p i := by
    obtain ⟨D,c,p,hp⟩ := word_rep G hg r s
    have hd : ∀ i, (p (w i)).natDegree ≤ D := fun i => (hp _).1.1
    obtain ⟨Q,hQ⟩ := A.along_polyK hd (A.small_coeff (p:=p) (c:=c) (D:=D) hw G.m (fun v => (hp v).1))
    exact ⟨Q,D,_,hQ,hd,fun i => (hp _).2⟩
  choose q hq using h
  let B : WMat A.K := Matrix.of q
  have ht : A.Fits G w (A.embedP.mapMatrix B) := hq
  obtain ⟨j,l,d,hc,hj,hl⟩ := ht.column hg
  let j' := A.smallInt j (A.b_mono hj (A.b_word hw))
  let l' := A.smallInt l (A.b_mono hl (A.b_word hw))
  obtain ⟨d',hd',hd⟩ := A.sign_up hc.hd
  refine ⟨B,ht.tracks,A.down_diag hg (ht.diag hg),j',l',d',A.down_column hg j' l' d' hd' ?_,
      ⟨j,rfl⟩,⟨l,rfl⟩⟩
  rw [hd];exact hc

lemma no_half (z : A.Z) : 2*z ≠ 1 := by
  induction z using Germ.inductionOn with | _ z =>
  intro h
  change A.z (fun i => (1+1)*z i) = A.z (fun _ => 1) at h
  obtain ⟨i,hi⟩ := (A.zeq.mp h).exists
  omega

lemma IntegerK.odd {A : Frame} {j l s t d : A.K} (hj : A.IntegerK j) (hl : A.IntegerK l)
    (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (hd : d=1 ∨ d= -1) {η : ℤ} (hη : Even η) :
    t*(d-2*j)-s*(η:A.K)*(2*l-d) ≠ 0 := by
  obtain ⟨x,hx⟩ := hj
  obtain ⟨y,hy⟩ := hl
  obtain ⟨u,rfl⟩ := hη
  intro h
  have aux {r : A.K} (hr : r=1 ∨ r= -1) :
      ∃ v : A.Z, algebraMap A.K A.R r = A.iZ v ∧ v*v=1 := by
    rcases hr with rfl|rfl
    · exact ⟨1,by simp⟩
    exact ⟨-1,by simp⟩
  obtain ⟨S,hS,_⟩ := aux hs
  obtain ⟨T,hT,hT'⟩ := aux ht
  obtain ⟨D,hD,hD'⟩ := aux hd
  change algebraMap A.K A.R j = A.iZ (A.z x) at hx
  change algebraMap A.K A.R l = A.iZ (A.z y) at hy
  have he := congrArg (algebraMap A.K A.R) h
  simp only [map_mul,map_sub,map_zero,map_intCast,map_ofNat,hx,hy,hS,hT,hD] at he
  have h' : T*(D-2*A.z x)-S*((u:A.Z)+u)*(2*A.z y-D) = 0 := by
    apply A.iZ_inj
    simpa only [map_mul,map_sub,map_zero,map_add,map_intCast,map_ofNat,Int.cast_add] using he
  let v := T*A.z x + S*(u:A.Z)*(2*A.z y-D)
  have he' : 2*v = T*D := by unfold v;linear_combination -h'
  apply A.no_half (v*(T*D))
  rw [← mul_assoc,he',mul_mul_mul_comm,hT',hD',one_mul]

lemma IntegerK.odd_dvd {A : Frame} {j l s t d : A.K} (hj : A.IntegerK j) (hl : A.IntegerK l)
    (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (hd : d=1 ∨ d= -1) {η : ℤ} (hη : Even η)
    {f : A.K[X]} (hf : Irreducible f) :
    ¬ f ∣ C t*(C d-2*C j)-C s*C (η:A.K)*(2*C l-C d) := by
  have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (hj.odd hl hs ht hd hη))
  rw [map_sub,map_mul,map_sub,map_mul,map_ofNat,map_mul,map_mul,map_sub,map_mul] at hu
  exact fun h => hf.not_dvd_one (h.trans hu.dvd)

end Frame

end
end SFP
