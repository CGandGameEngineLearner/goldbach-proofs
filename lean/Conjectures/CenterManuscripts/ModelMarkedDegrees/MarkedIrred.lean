import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedCore

noncomputable section
namespace MarkedIrred
open Conjectures.CenterManuscripts.ModelPaddedExistenceCore MvPolynomial

def atPt (g : R) (u : K × K) := eval ![u.1,u.2] g

lemma pull (p : M) (g : R) :
    ∃ r : R, ∃ n : ℕ, ∀ u, ev p.1 u ≠ 0 →
      atPt r u = ev p.1 u ^ n * atPt g (act p u) := by
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨C c,0,by intros; simp [atPt]⟩
  | add a b ha hb =>
    obtain ⟨r,n,hr⟩ := ha
    obtain ⟨s,m,hs⟩ := hb
    refine ⟨extK p.1 ^ m * r + extK p.1 ^ n * s,n+m,?_⟩
    intro u h
    specialize hr u h
    specialize hs u h
    unfold atPt at *
    rw [map_add,map_mul,map_mul,map_pow,map_pow,← ev_eq_eval_extK,hr,hs,map_add,pow_add]
    ring
  | mul_X a i ha =>
    obtain ⟨r,n,hr⟩ := ha
    refine ⟨r * extK (![p.2.1,p.2.2] i),n+1,?_⟩
    intro u h
    specialize hr u h
    unfold atPt at *
    rw [map_mul,hr,← ev_eq_eval_extK,map_mul,eval_X,pow_succ]
    fin_cases i <;> simp [act] <;> field_simp

lemma root {g : R} (h : ¬ IsUnit g) : ∃ u, atPt g u = 0 := by
  by_cases hz : g = 0
  · exact ⟨(0,0),by simp [atPt,hz]⟩
  obtain ⟨r,hr,s,hs⟩ := WfDvdMonoid.exists_irreducible_factor h hz
  obtain ⟨a,b,ha,_⟩ := exists_K_point_avoiding (g := 1) hr
    (fun hd => hr.not_isUnit (isUnit_of_dvd_one hd))
  exact ⟨(a,b),by simp [atPt,hs,ha]⟩

lemma prod (a b : R) (u : K × K) :
    atPt (a*b) u = atPt a u * atPt b u := map_mul (eval ![u.1,u.2]) a b

lemma nonunit {w : L} {q : M} (h : (U w q).Nonempty) : ¬ IsUnit (extK w) := by
  obtain ⟨u,hz,_⟩ := h
  rw [ev_eq_eval_extK] at hz
  intro hu
  exact (hu.map (eval ![u.1,u.2])).ne_zero hz

lemma disjointRoots {w : L} {a b : R} (hab : extK w = a*b)
    (smooth : ∀ u, ev w u = 0 → (∀ j, atPt (pderiv j (extK w)) u = 0) → False)
    (u : K × K) (ha : atPt a u = 0) (hb : atPt b u = 0) : False := by
  have hw : ev w u = 0 := by
    rw [ev_eq_eval_extK,hab,map_mul]
    exact mul_eq_zero.mpr (.inl ha)
  apply smooth u hw
  intro j
  rw [hab,pderiv_mul]
  change atPt (pderiv j a * b + a * pderiv j b) u = 0
  unfold atPt at ha hb ⊢
  rw [map_add,map_mul,map_mul,ha,hb,mul_zero,zero_mul,add_zero]

lemma detect {l w : L} {p q : M} (i : iso l w p q)
    (g : R) (u : K × K) (hu : u ∈ U w q) (hg : atPt g u ≠ 0) :
    ∃ r : R, ¬ extK l ∣ r ∧ ∀ v ∈ U l p, atPt g (act p v) = 0 → atPt r v = 0 := by
  obtain ⟨r,n,hr⟩ := pull p g
  obtain ⟨hv,he⟩ := i.2.2.2 u hu
  refine ⟨r,?_,fun v h e => by rw [hr v h.2,e,mul_zero]⟩
  have hne : atPt r (act q u) ≠ 0 := by
    rw [hr _ hv.2,he]
    exact mul_ne_zero (pow_ne_zero _ hv.2) hg
  rintro ⟨s,hs⟩
  apply hne
  rw [hs,prod]
  have hz : atPt (extK l) (act q u) = 0 := (ev_eq_eval_extK l (act q u)).symm.trans hv.1
  rw [hz,zero_mul]

lemma covered {l : L} {p : M} (hl : Irreducible (extK l)) (hi : (U l p).Nonempty)
    {r s : R} (hr : ¬ extK l ∣ r) (hs : ¬ extK l ∣ s)
    (h : ∀ t ∈ U l p, atPt r t = 0 ∨ atPt s t = 0) : False := by
  have hp : ¬ extK l ∣ extK p.1 := by
    obtain ⟨t,ht,ht'⟩ := hi
    rintro ⟨c,hc⟩
    apply ht'
    rw [ev_eq_eval_extK,hc,map_mul,← ev_eq_eval_extK,ht,zero_mul]
  have hd : extK l ∣ r*s := by
    refine dvd_of_vanish_on_open hl hp ?_
    intro x y h1 h2
    have ht : (x,y) ∈ U l p := ⟨by rwa [ev_eq_eval_extK],by rwa [ev_eq_eval_extK]⟩
    rw [map_mul]
    exact mul_eq_zero.mpr (h (x,y) ht)
  exact (hl.prime.dvd_or_dvd hd).elim hr hs

theorem ofFullTarget {l w : L} {p q : M} (hl : absq l) (i : iso l w p q)
    (full : ∀ u, ev w u = 0 → ev q.1 u ≠ 0)
    (smooth : ∀ u, ev w u = 0 → (∀ j, atPt (pderiv j (extK w)) u = 0) → False) :
    absq w := by
  change Irreducible (extK w)
  refine ⟨nonunit i.2.1,?_⟩
  intro a b hab
  by_cases ha : IsUnit a
  · exact Or.inl ha
  right
  by_contra hb
  have conv (u : K × K) : ev w u = atPt a u * atPt b u :=
    (ev_eq_eval_extK w u).trans (by change atPt (extK w) u = _; rw [hab,prod])
  obtain ⟨u,hu⟩ := root ha
  obtain ⟨v,hv⟩ := root hb
  have eu : ev w u = 0 := by rw [conv,hu,zero_mul]
  have evv : ev w v = 0 := by rw [conv,hv,mul_zero]
  obtain ⟨r,hr,er⟩ := detect i a v ⟨evv,full v evv⟩ (fun h => disjointRoots hab smooth v h hv)
  obtain ⟨s,hs,es⟩ := detect i b u ⟨eu,full u eu⟩ (disjointRoots hab smooth u hu)
  refine covered hl i.1 hr hs ?_
  intro t ht
  have he := (i.2.2.1 t ht).1.1
  rw [conv] at he
  exact (mul_eq_zero.mp he).imp (er t ht) (es t ht)

end MarkedIrred
