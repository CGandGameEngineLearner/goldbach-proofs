import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Expansion

namespace Bgp212.SquareH.Ranked
open B2
def shapeCode : List ℕ → ℕ
  | [] => 1
  | r::rs => (shapeCode rs <<< 6) + r

def code (a : Key) := (shapeCode a.1 <<< 128) + shapeCode a.2
def keySmaller (a b : Key) : Bool := decide (code a < code b)

def mergeAux : ℕ → Bag → Bag → Bag
 | 0, xs, ys => xs ++ ys
 | _+1, [], ys => ys
 | _+1, xs, [] => xs
 | n+1, (a,c)::xs, (b,d)::ys =>
   if keySmaller a b then (a,c) :: mergeAux n xs ((b,d)::ys)
   else if keySmaller b a then (b,d) :: mergeAux n ((a,c)::xs) ys
   else if a == b then (a, addC c d) :: mergeAux n xs ys
   else (b,d) :: mergeAux n ((a,c)::xs) ys

def merge (l r : Bag) := mergeAux (l.length + r.length) l r

def adjacent : Bag → List Bag
 | [] => []
 | [a] => [[a]]
 | a::b::cs => merge [a] [b] :: adjacent cs

def pairs : List Bag → List Bag
 | [] => []
 | [a] => [a]
 | a::b::cs => merge a b :: pairs cs

def coalesce : ℕ → List Bag → Bag
 | 0, l => l.flatten
 | _+1, [] => []
 | _+1, [a] => a
 | n+1, a::b::cs => coalesce n (pairs (a::b::cs))

def collect (l : Bag) : Bag := coalesce 15 (adjacent l)
def busy (n : ℕ) (e : Entry) : Bool := decide (n ≤ e.1.1.length)
def roundFast (n : ℕ) (l : Bag) :=
  merge (collect ((l.filter (busy n)).flatMap step)) (l.filter (fun e => !busy n e))
def layers : ℕ → Bag → Bag
  | 0,l => l
  | n+1,l => layers n (roundFast (n+1) l)
def boundedCheck (n s : ℕ) (a : Bag) (b : List Row) :=
  (merge (layers n (collect a)) (collect (mRows s b))).all fun e => zeroC e.2

end Bgp212.SquareH.Ranked

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok0 : fastAudit 0 13168189440000 (ps0.flatMap fun ab => pProd ab.1 ab.2) ms0 = true := by decide +kernel
end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok1 : fastAudit 1 13168189440000 (ps1.flatMap fun ab => pProd ab.1 ab.2) ms1 = true := by decide +kernel
end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok2 : fastAudit 2 13168189440000 (ps2.flatMap fun ab => pProd ab.1 ab.2) ms2 = true := by decide +kernel
end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok3 : fastAudit 3 13168189440000 (ps3.flatMap fun ab => pProd ab.1 ab.2) ms3 = true := by decide +kernel
end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok4 : fastAudit 4 13168189440000 (ps4.flatMap fun ab => pProd ab.1 ab.2) ms4 = true := by decide +kernel
end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok5 : fastAudit 5 13168189440000 (ps5.flatMap fun ab => pProd ab.1 ab.2) ms5 = true := by decide +kernel
end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem sq_ok6 : audit 6 13168189440000 (ps6.flatMap fun ab => pProd ab.1 ab.2) ms6 = true := by decide +kernel
end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok7 : fastAudit 7 13168189440000 (ps7.flatMap fun ab => pProd ab.1 ab.2) ms7 = true := by decide +kernel
end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok8 : fastAudit 8 13168189440000 (ps8.flatMap fun ab => pProd ab.1 ab.2) ms8 = true := by decide +kernel
end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok9 : fastAudit 9 13168189440000 (ps9.flatMap fun ab => pProd ab.1 ab.2) ms9 = true := by decide +kernel
end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok10 : fastAudit 10 13168189440000 (ps10.flatMap fun ab => pProd ab.1 ab.2) ms10 = true := by decide +kernel
end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok11 : fastAudit 11 13168189440000 (ps11.flatMap fun ab => pProd ab.1 ab.2) ms11 = true := by decide +kernel
end Bgp212.SquareH
end
