# Winning strategies in the even and balance games

These Lean 4 proofs give Player 2 winning strategies in two games introduced by Barmpalias, Zhang and Zhan in [*Compression of enumerations and gain*, §5][games].

- **Even game.** Player 2 wins for all sufficiently large $`k`$. In particular, $`k=2^{119}`$ suffices. Thus Player 1’s win for $`k=3`$ does not extend to all larger values of $`k`$. The case $`k=4`$ is not decided here.
- **Balance game.** Player 2 has a computable winning strategy for a fixed $`k`$. On every initial segment, Player 1 makes at most $`k`$ consecutive additions and Player 2 never makes two in a row.

The two proofs are independent. The balance strategy also gives a proof of gainless strong compression for every computably enumerable (c.e.) set.

[Even game](#the-even-game) · [Balance game](#the-balance-game) · [Previously proved results](#previously-proved-results) · [Build and verify](#build-and-verify)

## The even game

In each round Player 1 offers a set $`R`$ of $`k`$ distinct positive integers that Player 1 has never offered before. Player 2 must choose an even integer in $`[\min R,\max R]`$ that Player 2 has never chosen before. Either player may use a number previously chosen by the other. Player 2 wins by continuing to reply forever.

In [Theorem 5.3][three], Barmpalias, Zhang and Zhan prove that Player 1 wins for $`k=3`$. They ask who wins for larger values of $`k`$.

**Theorem E.** Player 2 has a deterministic online winning strategy for every $`k\ge k_0`$, where

$$
k_0 = 25\cdot 2^{100}(5^6+1)+1 < 2^{119}.
$$

Player 1 may choose each offer in response to the entire preceding play. We do not claim that $`k_0`$ is optimal.

**Proof idea.** Partition the positive integers into consecutive blocks of size $`25\cdot 2^{100}`$. Even after discarding the first and last blocks met by an offer, at least $`5^6`$ blocks remain. Take the first $`5^6`$ of these in order. Each of [six stages](Balance_Game/Transfer.lean#L315-L343) replaces every group of five blocks by one block between the first and last of the group. The final block lies wholly inside the offer’s span.

The difficulty is that different rounds can lead to the same block. The [five-room estimate](Balance_Game/Rooms.lean) bounds how often a block is selected across rounds. By the last stage, the number of selections of any block, including the current one, is at most the number of even integers it contains. Player 2 can therefore choose the least unused even integer in that block.

The declarations below are in `Balance_Game.Even`. The [strategy](Balance_Game/Upper.lean#L114) uses classical choice; the theorem makes no computability claim.

| Statement | Lean declaration |
| --- | --- |
| Player 2 wins for all $`k\ge k_0`$. | [`theoremE`](Balance_Game/Upper.lean#L117) |
| Player 2 wins for $`k=2^{119}`$. | [`concreteWin`](Balance_Game/Upper.lean#L121) |
| Player 1 does not win for every $`k\ge 4`$. | [`not_universal`](Balance_Game/Results.lean#L33) |
| Reordering an offer changes neither the reply nor the next state. | [`unordered`](Balance_Game/Even.lean#L359) |

## The balance game

Start with $`A=D=\varnothing`$ on $`\mathbb N=\{0,1,\ldots\}`$. In each round Player 1 adds a new number to $`A`$. Player 2 then passes or adds a new even number to $`D`$. The two sets may overlap.

For each cut $`y`$, keep just the additions in $`[0,y]`$, in chronological order. Write $`A`$ or $`D`$ according to which set received the number, omitting passes. Player 1 wins as soon as any of these words contains $`k+1`$ consecutive copies of the same letter. Player 2 wins by preventing this forever.

> **Remark on the corrected balance game.** We take the run condition to express the intention of the original design in [BZZ, §5.1][games]. On each initial segment, any time interval during which one player makes more than $`k`$ additions must contain an addition by the other. For example, if Player 1 adds $`4`$ and Player 2 then adds $`4`$, the word at $`4`$ gains both letters $`AD`$, although the second move does not change $`A\cup D`$. This is why we record the two additions separately rather than use the displayed score based on the union.

**Theorem D.** Player 2 has a computable online winning strategy for $`k=J`$, where

$$
J = 2^{305}+2^{152}+1.
$$

After every individual move, in every projection, each run of $`A`$ has length at most $`J`$ and each run of $`D`$ has length at most **one**.

**Proof idea.** For each cut $`y`$, track the length of the final run of $`A`$ in its word, taking the length to be zero if the word ends in $`D`$ or is empty. An addition at $`a`$ increases this length by one at every cut $`y\ge a`$. A reply at $`d`$ resets it to zero at every cut $`y\ge d`$.

Player 2 passes until some length reaches $`J`$. Let $`x`$ be the least such cut. The [allocation theorem](Balance_Game/Defense.lean#L33) supplies an unused even $`d\le x`$ that resets every terminal run of length $`J`$. Every cut that sees this reply ended in $`A`$ just before it, so the reply cannot create two consecutive copies of $`D`$.

The declarations below are in `Balance_Game.Balance`. The [response function](Balance_Game/Defense.lean#L37) is total on finite histories. [`Balance_Game.Bare.tapeDefense`](Balance_Game/Executable.lean#L13) proves that one ordinary Turing machine computes its replies.

| Statement | Lean declaration |
| --- | --- |
| Player 2 wins for $`k=J`$. | [`theoremD`](Balance_Game/Defense.lean#L39) |
| Both run bounds hold before and after each reply. | [`each_move`](Balance_Game/Results.lean#L60) |
| On an inconsistent history or a repeated input, the function passes. | [`total_extension`](Balance_Game/Results.lean#L68) |

## Previously proved results

The link between the balance game and compression is a bound on how long one enumeration can continue after the other has stopped changing. Once the $`D`$-prefix at a cut has settled, at most $`J`$ more additions to $`A`$ can occur there. Conversely, once the $`A`$-prefix has settled, at most one more addition to $`D`$ can occur there. This is the idea behind [BZZ, Proposition 5.1][prop]. Since $`D`$ uses only even positions, we can encode it by enumerating $`i`$ whenever $`2i`$ enters $`D`$.

Write $`X_n`$ for the first $`n`$ bits of the characteristic sequence of $`X`$. Let $`C`$ and $`K`$ denote plain and prefix-free Kolmogorov complexity. The relative order compares $`X`$ with $`Y`$ by requiring $`C(X_n\mid Y_n)=O(1)`$. For each $`H\in\{C,K\}`$, the absolute order requires $`H(X_n)\le H(Y_n)+O(1)`$. The constants are independent of $`n`$.

- **Gainless strong compression** ([Theorem A](Balance_Game/Final.lean#L74)). For every c.e. set $`X`$ there is a single c.e. set $`Y`$ such that, for $`m=\lfloor n/2\rfloor`$, both $`C(X_n\mid Y_m)`$ and $`C(Y_m\mid X_n)`$ are bounded independently of $`n`$.
- **Simultaneous least upper bounds** ([Theorem B](Balance_Game/Final.lean#L80)). Every pair of c.e. sets has a common c.e. join for all three orders. Competing upper bounds need not be c.e. The union of [representatives on the even and odd columns](Balance_Game/Final.lean#L106) gives such a join.
- **Density** ([Theorem C](Balance_Game/Final.lean#L84)). In each of the three orders, any two strictly comparable c.e. degrees have a c.e. degree strictly between them. The intermediate degree may depend on the order.

## Formalization

The [even game](Balance_Game/Even.lean#L13-L36) and the [balance game](Balance_Game/Balance.lean#L16-L98) use separate definitions of legal play. For the balance game, the proof checks all finite histories generated by fresh inputs, without assuming that the replies are legal or that the runs are bounded.

[`Balance_Game.Main.compiled`](Balance_Game/Final.lean#L8) translates the enumeration procedures and the three description machines to [deterministic one-tape Turing machines](Balance_Game/Turing.lean). [`Balance_Game.Main.verified`](Balance_Game/Final.lean#L133) proves Theorems A–C for exact shortest descriptions on optimal machines. The conclusions hold for [any choice of optimal machines](Balance_Game/Final.lean#L89).

## Build and verify

Use [Lean 4.24.0](lean-toolchain) and Lake. No external packages are required. From the repository root, run:

```sh
sh verify.sh
```

The [script](verify.sh) builds the library, runs the [statement and axiom checks](Checks.lean), and [replays the proofs](Recheck.lean) with Lean’s kernel. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See the [verification record](VERIFICATION.md) and [full output](verification-output.txt).

To import all the results:

```lean
import Balance_Game
```

## References

- **BZZ.** George Barmpalias, Xiaoyan Zhang and Bohua Zhan. *Compression of enumerations and gain*. Annals of Pure and Applied Logic **177**(10), 103792, 2026. [DOI](https://doi.org/10.1016/j.apal.2026.103792) · [arXiv:2304.03030v2](https://arxiv.org/abs/2304.03030v2). Section, theorem and page numbers above refer to the second arXiv version.

[games]: https://arxiv.org/pdf/2304.03030v2#page=16
[prop]: https://arxiv.org/pdf/2304.03030v2#page=17
[three]: https://arxiv.org/pdf/2304.03030v2#page=19
