import Conjectures.TriangleLogSaving.Dn04.Base

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 2000000 in
lemma projected (Z : ℕ → ℤ) :
    (target.map fun j => cost j * Z j).sum = (-Z 128714429 + (-Z 248669423 + (-Z 688250399 + (-Z 1044418559 + (-Z 1993661154 + (-Z 2146721189 + (-Z 2188933758 + (-Z 2781109739 + (Z 3017106918 + (Z 3026398274 + (Z 3068664744 + (Z 3104715213 + (-Z 3112563834 + (Z 3125554089 + (Z 3131935959 + (-Z 3164091663 + (Z 3191292143 + (Z 3197595809 + (Z 3251560233 + (Z 3260450529 + (Z 3311913903 + (Z 3327801659 + (Z 3348382343 + (Z 3349562388 + (Z 3375163584 + 0))))))))))))))))))))))))) := by
  have hc : (target.map fun j => (j, cost j)) = [(128714429,-1),(248669423,-1),(688250399,-1),(1044418559,-1),(1993661154,-1),(2146721189,-1),(2188933758,-1),(2781109739,-1),(3017106918,1),(3026398274,1),(3068664744,1),(3104715213,1),(3112563834,-1),(3125554089,1),(3131935959,1),(3164091663,-1),(3191292143,1),(3197595809,1),(3251560233,1),(3260450529,1),(3311913903,1),(3327801659,1),(3348382343,1),(3349562388,1),(3375163584,1)] := by decide +kernel
  have he := congrArg (fun ys : List (ℕ × ℤ) => (ys.map fun y => y.2 * Z y.1).sum) hc
  simp only [List.map_map,Function.comp_def,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,neg_mul,one_mul] at he
  exact he

end JD4
end
