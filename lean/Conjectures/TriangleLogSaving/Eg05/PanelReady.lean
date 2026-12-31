import Conjectures.TriangleLogSaving.Eg05.Panel

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open EG05.Local EG05.Uniform

structure Located (A F D E : ℕ) (x : Seed) : Prop where
  a : x.a ∈ (highBand A).primes
  b : x.b ∈ (lowBand F).primes
  c : x.c ∈ (lowBand A).primes
  d : x.d ∈ (highBand D).primes
  e : x.e ∈ (lowBand E).primes
  f : x.f ∈ (highBand F).primes
  g : x.g ∈ (highBand E).primes
  h : x.h ∈ (lowBand D).primes

variable {S M W A F D E : ℕ} {x : Seed}
lemma panel_located (hx : x ∈ (color (panel A F D E)).points) : Located A F D E x := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := Oct.mem_points.mp (color_mem.mp hx).1
  exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩

namespace Scales
variable (z : Scales S M W A F D E)
include z

lemma shape : Shape (panel A F D E) M W A F D E :=
  ⟨z.a.highLane,z.f.lowLane,z.a.lowLane,z.d.highLane,z.e.lowLane,
    z.f.highLane,z.e.highLane,z.d.lowLane⟩

lemma ad : 2*A ≤ D := by have := z.af; have := z.fd; omega
lemma ae : 2*A ≤ E := by have := z.ad; have := z.de; omega
lemma fe : 2*F ≤ E := by have := z.fd; have := z.de; omega

lemma fits : Fits (color (panel A F D E)) M := by
  intro x hx
  have p := panel_located hx
  exact ⟨z.a.hilo.pair p.a p.c,z.f.lohi.pair p.b p.f,z.d.hilo.pair p.d p.h,
    z.e.lohi.pair p.e p.g⟩

lemma ready (o : Seat) : Ready (o.turn (panel A F D E).box) M W := by
  cases o with
  | pq =>
    exact ⟨z.f.lohi.valid z.d.highLane z.e.highLane (.inr z.fd) (.inr z.fe) (.inl z.de),
      z.a.hilo.valid z.e.lowLane z.d.lowLane (.inr z.ae) (.inr z.ad) (.inr z.de)⟩
  | ps =>
    exact ⟨z.d.hilo.valid z.f.lowLane z.e.lowLane (.inl z.fd) (.inr z.de) (.inl z.fe),
      z.a.lohi.valid z.e.highLane z.f.highLane (.inr z.ae) (.inr z.af) (.inr z.fe)⟩
  | rq =>
    exact ⟨z.f.hilo.valid z.d.lowLane z.a.lowLane (.inr z.fd) (.inl z.af) (.inr z.ad),
      z.e.lohi.valid z.a.highLane z.d.highLane (.inl z.ae) (.inl z.de) (.inl z.ad)⟩
  | rs =>
    exact ⟨z.d.lohi.valid z.f.highLane z.a.highLane (.inl z.fd) (.inl z.ad) (.inr z.af),
      z.e.hilo.valid z.a.lowLane z.f.lowLane (.inl z.ae) (.inl z.fe) (.inl z.af)⟩

end Scales
end EG05
end
