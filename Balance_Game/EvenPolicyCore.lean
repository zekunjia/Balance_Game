import Balance_Game.Upper

/-! Executable lower, intermediate and upper transitions of the path policy.
Only the path, the current board and exact rational arithmetic are needed.
In particular the predicates on the whole forest are never evaluated. -/

namespace Balance_Game.Policy
open Balance_Game.Forest Balance_Game.Rank

/-- First board: pass the service up to the parent. Second choice: the
service location and board to use if the parent requests local service. -/
abbrev Options := Board × Block × Board

def leafOptions (f : Board) (v : Block) : Options :=
  let z := f v
  let d := 1 + U v.h z.y - U v.h (z.y-3)
  (set f v {z with y := z.y-3, d := z.d+1, s := z.s-d, w := z.w+3},
   v, set f v {z with y := z.y+1, d := z.d+1, s := z.s+d, w := z.w-1})

def extendOptions (f : Board) (w : Block) (prev : Block → Options) (u : Block) : Options :=
  let p := prev w
  let z := f u
  let d := cost f w - cost p.1 w
  let s' := z.s + Rprior u.h * d
  (set p.1 u {z with s := z.s-d},
   if Small u.h w.h then (u, set p.1 u {z with s := s', w := z.w-4})
   else if d < Q w.h then (p.2.1, set p.2.2 u {z with s := s'})
   else (u, set p.1 u {z with s := s', i := z.i+1, w := z.w-4}))

def options (f : Board) (u : Block) (ws : List Block) : Options :=
  ws.foldr (extendOptions f) (leafOptions f) u

def decideUpper (f : Board) (u w : Block) (p : Options) : Block × Board :=
  let z := f u
  let d := cost f w - cost p.1 w
  let r := U u.h (z.x+1) - U u.h z.x
  if Small u.h w.h then (u, set p.1 u {z with x := z.x-3, d := z.d+1, w := z.w-1})
  else if r ≤ d then (u, set p.1 u {z with x := z.x+1, d := z.d+1, w := z.w-1})
  else (p.2.1, set p.2.2 u {z with x := z.x-3, d := z.d+1, w := z.w+3})

/-- The input list omits its starting block. The distinct-endpoint
hypothesis in the correctness theorem ensures the list is nonempty. -/
def solve (f : Board) (u : Block) (ws : List Block) : Block × Board :=
  let w := ws.headD u
  decideUpper f u w (options f w ws.tail)

end Balance_Game.Policy
