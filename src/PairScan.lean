import PairGrid0
import PairGrid1
import PairGrid2
import PairGrid3
namespace Dual

def gs := grid0 ++ grid1 ++ grid2 ++ grid3

theorem ok : gs.all (valid bs) = true := by
  simp only [gs,List.all_append,ok0,ok1,ok2,ok3,Bool.and_true]

def distance (i : Nat) := (i-70)+(70-i)
def examine (n x y : Nat) :=
  let v := (distance x)^2+(distance y)^2
  decide (v < 2) || decide (2^135 ≤ v^n) || scan x y n bs (2^192-1) gs

def square (n r : Nat) (l count : Nat) :=
  spanB (fun x => spanB (examine n x) (70-r) (2*r+1)) l count

def radius : Nat → Nat
  | 11 => 70
  | 13 => 36
  | 17 => 15
  | 19 => 11
  | 23 => 7
  | 29 => 5
  | 31 => 4
  | 37 => 3
  | 41 => 3
  | 43 => 2
  | 47 => 2
  | 53 => 2
  | 59 => 2
  | 61 => 2
  | 67 => 2
  | 71 => 1
  | 73 => 1
  | 79 => 1
  | 83 => 1
  | 89 => 1
  | 97 => 1
  | 101 => 1
  | 103 => 1
  | 107 => 1
  | 109 => 1
  | 113 => 1
  | 127 => 1
  | 131 => 1
  | _ => 0

def checked (n : Nat) :=
  let r := radius n
  !eligible n || (decide (r ≤ 70) && decide (2^135 ≤ (r+1)^(2*n)) &&
    square n r (70-r) (2*r+1))
end Dual
