import Conjectures.TriangleLogSaving.Lc02.Cert
import Conjectures.TriangleLogSaving.Lc02.ColBase

namespace LC02

def certs : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, t :: ts => Prove.certify 24 p t && certs ps ts

lemma certs_ok {ps ts : List ℕ} (h : certs ps ts = true) : ∀ p ∈ ps, Nat.Prime p := by
  induction ps generalizing ts with
  | nil => simp
  | cons p ps ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [certs,Bool.and_eq_true] at h
      exact List.forall_mem_cons.mpr ⟨Prove.certify_sound h.1,ih h.2⟩

def check (l : List Col) (t : List ℕ) :=
  (l.all fun c => c.1 < k) && ((l.flatMap items).all chk) &&
    certs ((l.flatMap items).flatMap facs) t

lemma ofCheck (l : List Col) (t : List ℕ) (h : check l t = true) : Valid l := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at h
  refine ⟨fun c hc => of_decide_eq_true (h.1.1 c hc),fun r hr => ⟨h.1.2 r hr,?_⟩⟩
  intro p hp
  exact certs_ok h.2 p (List.mem_flatMap.mpr ⟨r,hr,hp⟩)

end LC02
