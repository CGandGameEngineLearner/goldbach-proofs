import Mathlib

namespace GeoShootAux

abbrev Tri := ℕ × ℕ × ℕ

def dot : List Tri → List Tri → ℕ → ℕ → ℕ → Tri
  | x :: xs, y :: ys, P, Q, R =>
      dot xs ys (P + x.1*y.1 + x.2.1*y.2.1) (Q + x.1*y.2.1 + x.2.1*y.1)
        (R + (x.1+x.2.1)*y.2.2 + (y.1+y.2.1+y.2.2)*x.2.2)
  | _, _, P, Q, R => (P, Q, R)

def red (D : ℕ) (t : Tri) : Tri := (t.1/D - t.2.1/D, t.2.1/D - t.1/D, t.2.2/D + 2)

def coefs (S HH : ℕ) : ℕ → ℕ → List Tri → List Tri → List Tri → List Tri × List Tri
  | 0, _, ar, br, _ => (ar, br)
  | m+1, k, ar, br, cr =>
      let bf := br.tail.reverse
      let af := ar.tail.reverse
      let cr' := red S (dot ar.tail bf 0 0 0) :: cr
      let D := S * HH * ((k+1) * (k+2))
      coefs S HH m (k+1) (red D (dot cr' bf 0 0 0) :: ar) (red D (dot cr' af 0 0 0) :: br) cr'

def sums : List Tri → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Tri × Tri
  | [], _, p, n, e, dp, dn, de => ((p, n, e), (dp, dn, de))
  | x :: xs, i, p, n, e, dp, dn, de =>
      sums xs (i-1) (p+x.1) (n+x.2.1) (e+x.2.2) (dp+i*x.1) (dn+i*x.2.1) (de+i*x.2.2)

abbrev St := Tri × Tri × Tri × Tri

def outp (H tl : ℕ) (s : Tri × Tri) : Tri × Tri :=
  ((s.1.1 - s.1.2.1, s.1.2.1 - s.1.1, s.1.2.2 + tl),
   (H*(s.2.1 - s.2.2.1), H*(s.2.2.1 - s.2.1), H*s.2.2.2 + tl))

def stepI (B H A N : ℕ) (st : St) : Option St :=
  let S := 2^B
  let u := st.1; let du := st.2.1; let v := st.2.2.1; let dv := st.2.2.2
  let tl := (S*A^(N+2)*((N+1)*H-N*A)*H*H) / (H^(N+1)*(H-A)^2) + 1
  if u.1+u.2.1+u.2.2 ≤ A*S ∧ v.1+v.2.1+v.2.2 ≤ A*S ∧ du.1+du.2.1+du.2.2 ≤ A*A*S ∧
      dv.1+dv.2.1+dv.2.2 ≤ A*A*S ∧ 2*A ≤ H ∧ 0 < A ∧ 1 ≤ N then
    let r := coefs S (H*H) (N-1) 0 [(du.1/H, du.2.1/H, du.2.2/H+2), u]
      [(dv.1/H, dv.2.1/H, dv.2.2/H+2), v] []
    let ou := outp H tl (sums r.1 N 0 0 0 0 0 0)
    let ov := outp H tl (sums r.2 N 0 0 0 0 0 0)
    some (ou.1, ou.2, ov.1, ov.2)
  else none

def runI (B H : ℕ) : List (ℕ × ℕ) → St → Option St
  | [], st => some st
  | (A, N) :: rest, st =>
      match stepI B H A N st with
      | some st' => runI B H rest st'
      | none => none

theorem asm_runI_append {B H : ℕ} : ∀ (s1 s2 : List (ℕ × ℕ)) (st st1 st2 : St),
    runI B H s1 st = some st1 → runI B H s2 st1 = some st2 →
    runI B H (s1 ++ s2) st = some st2 := by
  intro s1
  induction s1 with
  | nil =>
    intro s2 st st1 st2 h1 h2
    simp only [runI, Option.some.injEq] at h1
    subst h1
    simpa using h2
  | cons a s1 ih =>
    intro s2 st st1 st2 h1 h2
    obtain ⟨A, N⟩ := a
    simp only [List.cons_append, runI] at h1 ⊢
    cases hs : stepI B H A N st with
    | none => rw [hs] at h1; simp at h1
    | some st' =>
      rw [hs] at h1
      simp only at h1 ⊢
      exact ih s2 st' st1 st2 h1 h2

end GeoShootAux
