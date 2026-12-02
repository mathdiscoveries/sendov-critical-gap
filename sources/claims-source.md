# Primary Source Bundle for `sendov-critical-gap` (`SendovGap`)

Verbatim concatenation of the primary source documents formalized by `SendovGap` and `Challenge.lean`.
Stored as a regular file inside `findings/sendov-critical-gap/lean/sources/` so `ourotrix check-lean`
can hash-bind `source_doc_sha256` inside the finding directory without following symlinks outside it.

<!-- BEGIN SOURCE: Companion Paper Draft 3 LaTeX (primary) | path=hughes-sendov-critical-gap-draft3.tex | sha256=ae4fc3c487b715ed83a5b3c65c2909f6b9ab186c36a0a93fb730da93d4f9b024 -->
## Companion Paper Draft 3 LaTeX (primary)

% BEGIN OUROPEN GENERATED FRONTMATTER (managed from paper.toml — do not hand-edit)
\documentclass{hughes-article}

\seriesaccent{MATHDISCOVERIES}
\seriesmain{Complex Analysis Preprint}
\articletype{Research Preprint}
\draftnotice{AI-assisted preprint. No human mathematician has yet refereed the proof.}

\title{Quantitative Sendov Critical-Gap Bounds: Complex Quartic Lower Bound $31/100$, Certified Refutation of the $3/10$ Conjecture, and All-Degree Structural Barriers}
\pdftitletext{Sendov Critical Gap: c\_4 >= 31/100 \& Refutation of Miller c\_n >= 3/10}

\author{Tyler B.\ Hughes}
\affiliations{Independent Researcher, United States}
\suppinfo{}

\graphicalabstract{%
  \includegraphics[width=0.86\linewidth]{figures/hero_graphic.png}%
}

\abstracttext{%
  For $n\ge 2$, let $c_n$ be the largest $c$ such that every complex polynomial of degree $n$ with all zeros in the closed unit disk and a zero $a\in[0,1]$ has a critical point within $1-c\,a(1-a)$ of $a$. We prove $c_3=1/3$ and $c_4\ge 31/100$, so with Miller's boundary expansion $c_4\in[31/100,1/3]$; the lower bound combines an exact form of Cohn's second inequality with 384 Bernstein certificates. Exact polynomials with Gaussian-rational critical points give $c_{30}\le 7600/26{,}477<3/10$, refuting the universal constant $3/10$ conjectured in Miller's 2004 preprint. For $n\ge 3$, the two-channel boundary threshold is below $3/(2n)$ and Borcea's variance bound gives at most $1/n$; for $n\ge 4$ and $c<1/3$, Cohn's inequality excludes the single-cluster configuration near $a=1$; for $n\ge 6$, a critical point lies within $1-\frac{1}{2}\,a(1-a)$ of $a$ whenever $a\le k/(2n)$ with an integer $k\ge 1$ and $3^k\le n/2$. Lean 4 checks 13 of 13 main results and 8 of 8 abstract claims (31 comparator theorems). No human mathematician has yet refereed the proof. See companion page: \url{https://mathdiscoveries.org/results/sendov-critical-gap}.%
}

\input{numbers.gen.tex}
\input{trust-boundary.gen.tex}
\verificationscope{\tbVerificationScope}

\msccodes{30C10, 30C15, 26C10, 68V20}
\keywords{Sendov's conjecture, critical gap, Schur--Cohn stability, Bernstein polynomials, complex polynomials, Lean 4}
\footerleft{AI-assisted preprint $\cdot$ Not yet journal-refereed}
\footerright{Tyler B.\ Hughes $\cdot$ mathdiscoveries.org (2026)}
\titleformat{\section}[block]{\raggedright\sffamily\bfseries\fontsize{9.5}{11.5}\selectfont\color{hcsNavy}}{{\color{hcsNavy}\rule[0.3pt]{5.5pt}{5.5pt}}\hspace{5pt}\thesection.\hspace{4pt}}{0pt}{}
\titleformat{name=\section,numberless}[block]{\raggedright\sffamily\bfseries\fontsize{9.5}{11.5}\selectfont\color{hcsNavy}}{{\color{hcsNavy}\rule[0.3pt]{5.5pt}{5.5pt}}\hspace{5pt}}{0pt}{}
% END OUROPEN GENERATED FRONTMATTER

\usepackage[overload]{textcase}
\numberwithin{equation}{section}
\numberwithin{theorem}{section}

\newcommand{\cD}{\overline{\mathbb{D}}}
\newcommand{\xt}{\tilde{x}}
\newcommand{\yt}{\tilde{y}}
\newcommand{\qt}{\tilde{q}}
\newcommand{\Jt}{\tilde{J}}
\newcommand{\Wt}{\tilde{W}}
\newcommand{\Pit}{\tilde{\Pi}}
\newcommand{\at}{\tilde{a}}
\newcommand{\Qt}{\tilde{Q}}
\newcommand{\xgl}{\tilde{x}_{\mathrm{GL}}}
\newcommand{\ctwo}{c^{\mathrm{2ch}}}
\newcommand{\Rea}{\operatorname{Re}}
\newcommand{\Ima}{\operatorname{Im}}
\newcommand{\lean}[1]{\nolinkurl{#1}}
\appto\UrlBreaks{\do\_}
\newcommand{\SG}{\texttt{SendovGap}}
\newcolumntype{L}[1]{>{\raggedright\arraybackslash}p{#1}}
\providecolor{hcsMuted}{HTML}{4A5568}
\providecommand{\datesbox}[2]{\par\medskip\noindent\small\emph{Completed: #1; Last revised: #2.}\par}
\newcommand{\fittab}[1]{\sbox0{#1}\ifdim\wd0>\linewidth\resizebox{\linewidth}{!}{\usebox0}\else\usebox0\fi}
\newcommand{\tabnote}[1]{\par\vspace{2pt}{\raggedright\fontsize{7.3}{8.8}\selectfont\color{hcsMuted}#1\par}}
\newcommand{\compacttab}{\fontsize{7.3}{8.7}\selectfont\setlength{\tabcolsep}{3.0pt}}
\newcommand{\smalltab}{\fontsize{7.1}{8.4}\selectfont\setlength{\tabcolsep}{2.4pt}}

\begin{document}
\maketitle

% ===========================================================================
\section{Introduction and Main Results}\label{sec:intro}
% ===========================================================================

Let $p$ be a complex polynomial of degree $n\ge 2$ whose zeros all lie in the
closed unit disk $\cD=\{z\in\mathbb{C}:|z|\le 1\}$, and let $a$ be one of those
zeros. Sendov's conjecture asks whether some critical point of $p$ lies within
distance $1$ of $a$. Hayman recorded the problem~\cite{hayman1967} under an
erroneous attribution to Ilieff, corrected in Hayman and Lingham's Problem~4.5
\cite{haymanlingham2019}. Mazur proved the conjecture for every degree with a
companion Lean formalization,\footnote{L.~Mazur, \emph{A computer-assisted proof
of Sendov's conjecture}, ProofAtlas, public version of 5~August 2026,
\url{https://www.proofatlas.ai/formalizations/sendov-conjecture/} (accessed
30~November 2026; self-hosted without a DOI, arXiv, or zbMATH registry
identifier).} and Tao digested that proof in a second Lean~4 development that
also proves the strict Phelps--Rodriguez
form~\cite{tao2026sendov,phelpsrodriguez1972}.

Sendov's theorem bounds the critical distance by $1$, yet it does not quantify
how far below $1$ the nearest critical point must sit for an interior zero $a$.
Following Miller~\cite{miller2004,miller2025}, we normalize $p$ to be monic and
rotate so $a\in[0,1]$, writing $S_n(a)$ for the set of polynomials
\begin{equation}\label{eq:poly-def}
  p(z)=(z-a)\prod_{k=1}^{n-1}(z-z_k),\qquad |z_k|\le 1,
\end{equation}
and defining the nearest critical distance, extremal radius, and quadratic
constant
\begin{equation}\label{eq:gap-def}
\begin{aligned}
  d(p,a)&:=\min_{p'(\zeta)=0}|\zeta-a|,\qquad
  r_n(a):=\sup_{p\in S_n(a)}d(p,a),\\
  c_n&:=\inf_{0<a<1}\frac{1-r_n(a)}{a(1-a)}.
\end{aligned}
\end{equation}
At $a=0$, comparing $p'(0)=\prod_k(-z_k)$ with $p'(z)=n\prod_j(z-w_j)$ yields
$n\prod_j|w_j|\le 1$, so $r_n(0)=n^{-1/(n-1)}<1$ (attained by $z^n-z$). At
$a=1$, $z^n-1$ attains $r_n(1)=1$ by Rubinstein's Theorem~1~\cite{rubinstein1968}.
The weight $a(1-a)$ thus tracks the interior margin $1-r_n(a)$. Equivalently,
and matching our Lean library, call $c\in\mathbb{R}$ \emph{admissible for degree
$n$} if for every $a\in[0,1]$ and $p\in S_n(a)$ some critical point $\zeta$
satisfies $|\zeta-a|\le 1-c\,a(1-a)$. Lemma~\ref{lem:admissible} shows that $c$
is admissible if and only if $c\le c_n$.

\subsection{Prior Work}\label{sec:prior-fence}
Three strands of prior work frame the quantitative $c_n$ problem
(Table~\ref{tab:priorwork}).

\emph{Qualitative Sendov theorems.} Classical results established the conjecture
in low degrees and special configurations: Rubinstein (degrees $3,4$ and unit-circle
zeros)~\cite{rubinstein1968}, Goodman--Rahman--Ratti (announced stronger disk
for unit-circle zeros)~\cite{goodman1969}, Meir--Sharma (degree $5$)~\cite{meirsharma1969},
Schmeisser ($p(0)=0$ and vertices on the circle)~\cite{schmeisser1969}, Rahman
(exact cubic radius, Theorem~2)~\cite{rahman1972}, Phelps--Rodriguez~\cite{phelpsrodriguez1972},
Bojanov--Rahman--Szynal (all-degree bound, Theorem~1)~\cite{bojanov1985}, Borcea
(at most six distinct zeros)~\cite{borcea1996}, Brown--Xiang (degree $\le 8$)~\cite{brownxiang1999},
surveyed by Rahman--Schmeisser~\cite{rahmanschmeisser2002}. For large degree,
D\'egot~\cite{degot2014} and Chalebgwa~\cite{chalebgwa2020} proved fixed-$a$
thresholds, Tao proved the conjecture for sufficiently large $n$~\cite{tao2022},
and Zhang made the threshold effective at $n\ge 10^{200000}$~\cite{zhang2026eff}.
Mazur's ProofAtlas proof and Tao's digestion~\cite{tao2026sendov} then settled
all degrees, alongside An's reduced-computer scalar reduction~\cite{an2026},
Zhang's quadratic Tang--Zhang inequality~\cite{zhang2026tz}, and the
higher-derivative theorems of Ismoilov--Li--Rakhimov--Tan~\cite{ismoilov2026}.
None of these results yields an explicit $c_n>0$.

\emph{Borcea's variance conjecture.} For zeros $z_1,\dots,z_n$ with centroid
$\bar z=\frac1n\sum_k z_k$, Borcea's root $2$-variance is
$\sigma_2(p)^2=\frac1n\sum_k|z_k-\bar z|^2$~\cite{khavinson2011}. Bouthat and
Fallat~\cite{bouthatfallat2026} ($178{,}274$ certified regions for $4\le n\le 2047$,
$12{,}604$ at $n=4$) and Zhang~\cite{zhang2026borcea} ($33{,}671$ certified leaf
boxes for $4\le n\le 10^5$, $532$ at $n=4$) independently proved
$d(p,a)\le\sigma_2(p)$ for all $n\ge 2$. Neither paper states a bound on $c_n$
in its main results;
our short deduction from $\sigma_2(p)^2\le 1-(1-a^2)/n$ and
\begin{equation}\label{eq:borcea-3line}
  \Bigl(1-\frac{a(1-a)}{n}\Bigr)^2-\Bigl(1-\frac{1-a^2}{n}\Bigr)
  =\frac{(1-a)^2(n+a^2)}{n^2}\ge 0
\end{equation}
gives $c_n\ge 1/n$ (Proposition~\ref{prop:borcea}, taking the variance theorem as
an explicit hypothesis), while Theorem~\ref{thm:borceacap} proves this method
cannot pass $1/n$.

\emph{Miller's quantitative program.} Miller's Conjecture~1~\cite{miller2004}
proposed $r(\beta)\le 1-\frac{3}{10}\beta(1-\beta)$ for all $n\ge 2$, matching
the quintic boundary slope from his 2005 expansion~\cite{miller2005}: Theorem~1
and the Section~2 table give $r_n(a)=1-C_n(1-a)+O((1-a)^2)$ as $a\to 1^-$ with
$C_4=1/3$ and $C_5=3/10$ (attained by the real polynomials of Proposition~7,
with $r_4$ detailed in Corollary~4), which immediately implies $c_4\le 1/3$ and
$c_5\le 3/10<1/3$. In~\cite{miller2025}, Miller proved $c_2=1/2$ and $c_3=1/3$
(Theorem~3, via Rahman's cubic radius), $1/3$ for real quartics (Theorem~5),
$\val{miller_c}$ near $\beta=1$ with an $n$-dependent neighborhood (Theorem~6),
$1/2$ for collinear zeros (Theorem~7), and $1/3$ for one distinct critical point
(Theorem~8); he noted Lemma~4 fails for nonreal quartics at $\beta=0.674$,
weakened the universal conjecture to $\inf_n c_n>0$ (Conjecture~1), proposed
$c_4=1/3$ and $c_5=3/10$ (Section~4.1, Conjecture~9, Table~2), presented
uncertified floating-point gap ratios below $\val{miller_c}$ (Table~10), and
conjectured a limiting constant near $0.233$ (Conjecture~13). We establish the
unconditional complex quartic lower bound $c_4\ge\val{c4_lo}$ (placing
$c_4\in[\val{c4_lo},1/3]$) and kernel-checked exact rational refutations of the
2004 constant $\val{miller_c}$.

\begin{table*}[t]
  \centering
  \caption{Prior work on Sendov's problem and its implications for the quadratic constants $c_n$.}
  \label{tab:priorwork}
  \compacttab
  \begin{tabular}{@{}L{0.17\textwidth}L{0.23\textwidth}L{0.27\textwidth}L{0.27\textwidth}@{}}
    \hcstoprule
    \textbf{Strand} & \textbf{Sources} & \textbf{Established statement} & \textbf{Relation to this paper} \\
    \midrule
    Qualitative Sendov and Phelps--Rodriguez & Rubinstein~\cite{rubinstein1968}; Meir--Sharma~\cite{meirsharma1969}; Brown--Xiang~\cite{brownxiang1999}; Tao~\cite{tao2022}; Mazur (ProofAtlas, 2026); Tao~\cite{tao2026sendov} & $r_n(a)\le 1$ ($n\ge 2$), $r_n(a)<1$ on $[0,1)$; Lean formalizations by Mazur and Tao & Only endpoints $a\in\{0,1\}$ enter our proofs (reproved in \SG); no explicit $c_n>0$ follows. \\
    Borcea $2$-variance & Khavinson et al.~\cite{khavinson2011}; Bouthat--Fallat~\cite{bouthatfallat2026}; Zhang~\cite{zhang2026borcea} & $d(p,a)\le\sigma_2(p)$ for all $n\ge 2$ via certified region covers & Our Proposition~\ref{prop:borcea} deduces $c_n\ge 1/n$; Theorem~\ref{thm:borceacap} proves the $1/n$ cap. \\
    Miller's program & Rahman~\cite{rahman1972}; Miller~\cite{miller2004,miller2005,miller2025} & $c_2=1/2$, $c_3=1/3$, real quartics $1/3$; boundary expansion $c_4\le 1/3$, $c_5\le 3/10$; conjectured $c_4=1/3, c_5=3/10$; uncertified numerics $<\val{miller_c}$ & Theorem~\ref{thm:cubic} reproves $c_3=1/3$; Theorem~\ref{thm:quartic} gives complex $c_4\ge\val{c4_lo}$ ($c_4\in[\val{c4_lo},1/3]$); Theorems~\ref{thm:miller2004}--\ref{thm:separation} certify the refutation of $\val{miller_c}$. \\
    \midrule
    \textbf{This paper} & \textbf{Theorems \ref{thm:cubic}--\ref{thm:logwindow}; library \SG} & \textbf{$c_3=1/3$; $c_4\ge\val{c4_lo}$, finite $c_4\le\val{c4_up}$; \valword{wit_count} exact witnesses; barriers and windows} & \textbf{All $\val{g11_main}$ main theorems kernel-checked in Lean~4; exact $c_4$ and $\inf_n c_n>0$ remain open.} \\
    \hcsbottomrule
  \end{tabular}
\end{table*}

\subsection{Main Results}\label{sec:main}
Our main results organize into five groups, each formalized directly in \SG\
(Section~\ref{sec:verification}). First, we reprove $c_3=1/3$ directly and give
a computer-free quartic lower bound. Second, we certify complex $c_4\ge\val{c4_lo}$
above Miller's $\val{miller_c}$. Third, \valword{wit_count} exact Gaussian-rational
witnesses certify finite upper bounds and refute $\val{miller_c}$. Fourth, we establish structural barriers for the two-channel, Gauss--Lucas, single-cluster Cohn, and variance methods. Fifth, we prove all-degree centre windows at $c=1/2$.

\begin{highlightbox}
\begin{theorem}[Complex cubics]\label{thm:cubic}
  The supremum of the constants admissible for degree $3$ equals $1/3$.
\end{theorem}
\begin{theorem}[A computer-free quartic bound]\label{thm:sos}
  The constant $1/6$ is admissible for degree $4$.
\end{theorem}
\begin{theorem}[Complex quartics]\label{thm:quartic}
  The constant $\val{c4_lo}$ is admissible for degree $4$, and every constant
  admissible for degree $4$ is at most $\val{c4_up}$.
\end{theorem}
\end{highlightbox}

Theorem~\ref{thm:cubic} gives $c_3=1/3$ via an exact polar sum-of-squares
identity without citing Rahman's cubic radius; Theorem~\ref{thm:sos} reaches
the sharp scalar polar limit $1/6$ (Proposition~\ref{prop:j3sharp}).
Theorem~\ref{thm:quartic} gives
$\val{c4_borcea}<\val{c4_twoch}<\val{miller_c}<\val{c4_lo}\le c_4\le\val{c4_up}\approx\val{c4_up_dec}$,
clearing Borcea's $1/4$, the two-channel threshold $\val{c4_twoch}$, and
Miller's $\val{miller_c}$ across \valword{q4_pieces} rational intervals
($\val{q4_checks}$ Bernstein checks in Lean). With Miller's asymptotic upper
bound $c_4\le 1/3$~\cite{miller2005}, this places $c_4\in[\val{c4_lo},1/3]$,
while the upper half of Theorem~\ref{thm:quartic} comes from one explicit
finite-basepoint polynomial in the kernel.

\begin{highlightbox}
\begin{theorem}[The constant $1/3$ fails]\label{thm:onethird}
  It is not true that $1/3$ is admissible for every degree $n\ge 3$.
\end{theorem}
\begin{theorem}[Miller's constant fails]\label{thm:miller2004}
  It is not true that $\val{miller_c}$ is admissible for every degree $n\ge 2$.
\end{theorem}
\begin{theorem}[Separation from the quartic constant]\label{thm:separation}
  Every constant admissible for degree $30$ is at most $\val{c30_up}$, every
  constant admissible for degree $25$ is at most $\val{c25_up}$,
  $\val{c30_up}<\val{c25_up}<\val{miller_c}<\val{c4_lo}$, and $\val{c4_lo}$ is
  admissible for degree $4$.
\end{theorem}
\begin{theorem}[A witness with nonreal coefficients]\label{thm:nonreal}
  There is a monic polynomial $p\in\mathbb{C}[z]$ of degree $12$ with all zeros
  in $\cD$ and a zero at $a=\val{n12qi_a}$ such that some coefficient of $p$
  has nonzero imaginary part and every critical point $\zeta$ of $p$ satisfies
  $|\zeta-a|\ge\val{n12qi_rlo}$. Moreover, every constant admissible for degree
  $12$ is at most $\val{c12qi_up}$.
\end{theorem}
\end{highlightbox}

Table~\ref{tab:witnesses} records all \valword{wit_count} exact witnesses. At
$n=5$, the finite witness gives $c_5\le\val{c5_up}\approx\val{c5_up_dec}<1/3$
(Theorem~\ref{thm:onethird} also follows asymptotically from Miller's
$c_5\le 3/10$~\cite{miller2005}). At $n=25$ and $n=30$, exact rational witnesses
certify $c_{30}\le\val{c30_up}\approx\val{c30_up_dec}<\val{miller_c}$, refuting
Miller's 2004 conjecture~\cite{miller2004} (suggested numerically
in~\cite{miller2025}) and proving $\inf_{n\ge 2}c_n\le c_{30}<c_4$.

\begin{highlightbox}
\begin{theorem}[Two-channel ceiling]\label{thm:twoch}
  For every integer $n\ge 3$, the two-channel boundary threshold
  \begin{equation*}
    \ctwo_n:=\frac{(n-2)(9n^2-28n+27)}{6n(n^3-4n^2+6n-5)}
  \end{equation*}
  satisfies $\ctwo_n<3/(2n)$.
\end{theorem}
\begin{theorem}[Gauss--Lucas adds nothing to the polar channel]\label{thm:gl}
  Let $m\ge 1$ be an integer, let $0<a<1$ and $R>0$, and put
  $\xgl(a,R):=(R^2+a^2-1)/(2aR)$, assuming $\xgl(a,R)\ge -1$. If a real number
  $\xt\ge -1$ satisfies $\int_0^1 P_R(t,\xt)^{m/2}\,dt\ge 1$, with $P_R$ the
  polar quadratic~\eqref{eq:polarquad}, then $\xt>\xgl(a,R)$.
\end{theorem}
\begin{theorem}[Single-cluster slope]\label{thm:sc2}
  Let $n\ge 4$ and $c<1/2$. For $\varepsilon\in(0,1)$ put $a=1-\varepsilon$,
  $R=1-c\,a\varepsilon$, $\alpha=R-a$, $Q_0=(R^n-\alpha^n)/a$,
  $Q_1=(Q_0-n\alpha^{n-1})/a$, $E_1=-a-n\alpha$, and
  \begin{equation*}
    M_n(c,\varepsilon):=(1-Q_0^2)-|Q_1+E_1Q_0| .
  \end{equation*}
  Then $M_n(c,\varepsilon)/\varepsilon\to(3c-1)n$ as $\varepsilon\to 0^+$.
\end{theorem}
\begin{theorem}[The variance bound stops at $1/n$]\label{thm:borceacap}
  Let $n\ge 3$ and $c>1/n$. For $a\in[0,1]$ let $P_{n,a}$ be the monic
  polynomial $(z-a)(z^2+az+1)(z^2-1)^{(n-3)/2}$ when $n$ is odd and
  \begin{equation*}
    (z-a)(z+1)(z^2-(1-a)z+1)(z^2-1)^{(n-4)/2}
  \end{equation*}
  when $n$ is even. Then some $a\in(0,1)$ satisfies
  $1-c\,a(1-a)<\sigma_2(P_{n,a})$.
\end{theorem}
\end{highlightbox}

Here $\ctwo_3=1/3$, $\ctwo_4=\val{c4_twoch}$, and
$\ctwo_n=\frac{3}{2n}-\frac{5}{3n^2}+O(n^{-3})$. Propositions~\ref{prop:slopes}
and~\ref{prop:feasible} show that above $\ctwo_n$ both channels admit a common
solution near $a=1$, and Theorem~\ref{thm:gl} shows the Gauss--Lucas half-plane
is already implied strictly by the polar channel. By contrast,
Theorem~\ref{thm:sc2} and Corollary~\ref{cor:sc2} show that Cohn's second
inequality excludes the single cluster below $1/3$ for every $n\ge 4$.
Theorem~\ref{thm:borceacap} uses $P_{n,a}\in S_n(a)$ with
$\sigma_2(P_{n,a})^2=1-(1-a^2)/n$ to cap Borcea's $2$-variance method at $1/n$.

\begin{highlightbox}
\begin{theorem}[Centre window]\label{thm:window}
  Let $n\ge 2$, $a\le 1/n$, and $p\in S_n(a)$. Then some critical point $\zeta$
  of $p$ satisfies $|\zeta-a|\le 1-\frac12 a(1-a)$.
\end{theorem}
\begin{theorem}[Logarithmic window]\label{thm:logwindow}
  Let $n\ge 6$, put $k_n:=\lfloor\log_3\lfloor n/2\rfloor\rfloor$, and let
  $a\le k_n/(2n)$ and $p\in S_n(a)$. Then some critical point $\zeta$ of $p$
  satisfies $|\zeta-a|\le 1-\frac12 a(1-a)$.
\end{theorem}
\end{highlightbox}

Note $k_n=\lfloor\log_3(n/2)\rfloor\ge 1$ for $n\ge 6$; at $n=486$ this reaches
$a\le\val{win_last_end}$, \valword{win_last_k} times the width $1/(2n)$.

\begin{figure*}[t]
  \centering
  \includegraphics[width=0.78\textwidth]{figures/discovery_architecture.png}
  \caption{Proof architecture linking the problem to four channels: (A)~polar
    and origin integrals (Lemmas~\ref{lem:polar}--\ref{lem:tangent}); (B)~Cohn's
    second inequality in Golden-Quartic form (Lemmas~\ref{lem:sc2}--\ref{lem:secant},
    Proposition~\ref{prop:defeat}); (C)~exact $\mathbb{Z}[i]$ Schur--Cohn
    witnesses (Proposition~\ref{prop:sc-step}); (D)~structural barriers
    (Section~\ref{sec:barriers}). The ledger marks all $\val{g11_main_cmp}$ of
    $\val{g11_main}$ main theorems as comparator-restated in Lean~4 (along
    with all eight abstract claims across $\val{cmp_theorems}$ comparator
    theorems), plus \val{g11_support_lean} supporting statements in Lean,
    $\val{g11_support_written}$ written, and \valword{g11_support_cert}
    Python-certified.}
  \label{fig:arch}
\end{figure*}

\begin{pythonbox}[breakable=false]{Concept in Action: Exact Separation and Two-Channel Wall Check}
\begin{Verbatim}[fontsize=\scriptsize]
from fractions import Fraction as F
assert F(2*(9*16 - 28*4 + 27), 24*19) == F(59, 228)
assert F(7600,26477) < F(27086,92391) < F(3,10) < F(31,100)
a, xt, c = F(99999, 100000), F(999999, 1000000), F(31, 100)
R = 1 - c * a * (1 - a)
A, B, s1 = 3*a*a + 1, a*(4*R - 3/R), (1 - a*a) / R
q = F(1, 2) - F(2, 3)*(a/R)*xt + F(1, 4)*(a/R)**2
rem, w2 = 4*R**3 - 12*R*a*a*q, A*A - 2*A*B*xt + B*B
assert (a + s1 * xt) ** 4 - a ** 4 > 4 * s1 * xt
assert rem * rem < w2
\end{Verbatim}
\end{pythonbox}

This snippet runs verbatim inside our hermetic script: it checks
$\ctwo_4=\val{c4_twoch}$, the separation chain of Theorem~\ref{thm:separation},
and that $(a,\xt)=(\val{defeat_a},\val{defeat_xt})$ satisfies both channels at
$c=\val{c4_lo}$ (Proposition~\ref{prop:defeat}), proving a third channel is needed.

\subsection{Formal Verification and Scope of Counts}\label{sec:verification}
Every main theorem is formalized in Lean~4~\cite{moura2021lean4} with
Mathlib~\cite{mathlib2020} in the library \SG\ (\valword{lean_files} files,
$\val{lean_lines}$ lines: \texttt{SendovGap.lean}, \texttt{Basic.lean},
\texttt{QuarticCert.lean}, \texttt{CubicAndQuartic.lean}, \texttt{MillerCert.lean},
\texttt{MillerRefutation.lean}, \texttt{BoundaryAndWindows.lean}, and
\texttt{Verify.lean}). All $\val{lean_decls}$ public declarations pass an axiom
audit with zero \texttt{sorry} and zero \texttt{native\_decide}
($\val{lean_axfree}$ axiom-free; $\val{lean_std}$ using only \texttt{propext},
\texttt{Classical.choice}, and \texttt{Quot.sound}), and a separate comparator
file restates $\val{cmp_theorems}$ library theorems under those
\valword{cmp_axioms} axioms. Section~\ref{sec:trust-boundary} registers
$\val{g11_claims}$ claims: all $\val{g11_main}$ main theorems (and all eight
abstract claims) are kernel-checked and restated in the comparator
($\val{g11_main_cmp}$ of $\val{g11_main}$ main theorems, zero comparator debt),
while among the $\val{g11_support}$ supporting statements,
\val{g11_support_lean} are in Lean (Proposition~\ref{prop:borcea} conditional
on the Borcea hypothesis), \valword{g11_support_written} have written proofs
(Lemma~\ref{lem:admissible} and Propositions~\ref{prop:j3sharp},
\ref{prop:feasible}, and~\ref{prop:quarter}, left outside the frozen library
for future hardening), and \valword{g11_support_cert} rests on a companion
Python certificate (Proposition~\ref{prop:companion}).

Sections~\ref{sec:cubic-quartic}--\ref{sec:barriers} prove
Theorems~\ref{thm:cubic}--\ref{thm:logwindow} in order;
Section~\ref{sec:trust-boundary} gives the trust boundary, and
Section~\ref{sec:closing} closes with open problems, AI disclosure, and
reproducibility.

% ===========================================================================
\section{Cubic Exactness and the Quartic Bound \texorpdfstring{\NoCaseChange{\boldmath$c_4\ge\val{c4_lo}$}}{c\_4 >= 31/100}}\label{sec:cubic-quartic}
% ===========================================================================

\subsection{Admissible Constants and Channel Notation}
\begin{lemma}[Admissible constants]\label{lem:admissible}
  Let $n\ge 2$ and allow $c_n=-\infty$. A real number $c$ is admissible for
  degree $n$ if and only if $c\le c_n$. Consequently, an upper bound for every
  admissible constant is an upper bound for $c_n$, and if the admissible
  constants for degree $n$ form a nonempty set, its supremum equals $c_n$.
\end{lemma}

\begin{proof}
  At $a\in\{0,1\}$ the weight vanishes and $d(p,a)\le 1$ holds
  (\lean{satisfiesSendovGap_zero}, \lean{satisfiesSendovGap_one}). For
  $a\in(0,1)$, $p'$ has finite nonempty zero set, so some critical point lies
  within $\rho$ of $a$ exactly when $d(p,a)\le\rho$. Thus $c$ is admissible if
  and only if $d(p,a)\le 1-c\,a(1-a)$ for all $a\in(0,1)$ and $p\in S_n(a)$,
  which is $c\le(1-r_n(a))/(a(1-a))$ for every $a\in(0,1)$, namely $c\le c_n$.
\end{proof}

Fix $n\ge 2$, $m:=n-1$, and $p\in S_n(a)$ with zeros $a,z_1,\dots,z_m$ and
critical points $w_1,\dots,w_m$ satisfying $|w_j-a|\ge R>0$ for $a\in(0,1)$.
Define the rescaled reciprocal critical points and mean
\begin{equation}\label{eq:qtilde}
  \qt_j:=\frac{R}{a-w_j},\qquad
  \tilde\mu_1:=\frac1m\sum_{j=1}^m\qt_j=\xt+i\yt,
\end{equation}
so $|\qt_j|\le 1$ and $\xt^2+\yt^2\le 1$. Set $s_1:=(1-a^2)/R$, $\at:=a/R$,
$\Jt:=\bigl(\prod_j\qt_j\bigr)\bigl(\prod_k z_k\bigr)$ ($|\Jt|\le 1$), and
define the \emph{polar} and \emph{origin quadratics}
\begin{equation}\label{eq:polarquad}
  P_R(t,x):=a^2+2as_1xt+s_1^2t^2,\qquad
  \Qt(t,x):=1-2\at xt+\at^2t^2 .
\end{equation}
For $x\ge -1$ and $t\ge 0$, $P_R(t,x)\ge(a-s_1t)^2\ge 0$ and $P_R$ is
nondecreasing in $x$.

\subsection{The Polar and Origin Channels at Radius $R$}
Adapting the polar and origin inequalities of Tao's digestion of Mazur's
proof~\cite{tao2026sendov} from $R=1$ to general $R>0$ gives two core channels.

\begin{lemma}[Polar channel]\label{lem:polar}
  Let $m\ge 1$, $0<a<1$ and $R>0$. Let $p=(z-a)\prod_{k=1}^m(z-z_k)$ with
  $|z_k|\le 1$, let $p'=(m+1)\prod_{j=1}^m(z-w_j)$ with $|w_j-a|\ge R$ for
  every $j$, and define $\qt_j$ and $\xt=\frac1m\sum_j\Rea\qt_j$ as
  in~\eqref{eq:qtilde}. Then
  \begin{equation}\label{eq:polar}
    1\le\int_0^1 P_R(t,\xt)^{m/2}\,dt .
  \end{equation}
\end{lemma}

\begin{proof}
  Integrating $p'$ along $u(t)=a+t(1-a^2)/a$ from $a$ to $1/a$ and dividing by
  $p'(a)=\prod_k(a-z_k)=(m+1)\prod_j(a-w_j)$ yields
  $\prod_{k=1}^m\frac{1-az_k}{a-z_k}=\int_0^1\prod_{j=1}^m(a+s_1t\qt_j)\,dt$.
  Since $|1-az_k|^2-|a-z_k|^2=(1-a^2)(1-|z_k|^2)\ge 0$, the left modulus is at
  least $1$. Inside the integral, $|a+s_1t\qt_j|^2\le a^2+2as_1t\Rea\qt_j+s_1^2t^2$
  by $|\qt_j|\le 1$, and the arithmetic--geometric mean inequality gives
  \eqref{eq:polar}.
\end{proof}

\begin{lemma}[Origin channel]\label{lem:origin}
  Let $m\ge 2$ and $0<a<R\le 1$, and let $p$, $z_k$, $w_j$, $\qt_j$ be as in
  Lemma~\ref{lem:polar}. Put $\tilde\mu_1=\frac1m\sum_j\qt_j$,
  $\xt=\Rea\tilde\mu_1$, $\Jt=\prod_j\qt_j\prod_kz_k$, $A:=ma^2+1$,
  $B:=a\bigl((m+1)R-m/R\bigr)$ and $\Wt_R:=A-B\tilde\mu_1$. Then
  \begin{equation}\label{eq:origin-raw}
  \begin{aligned}
    (m+1)R^m&\le|\Jt|\,|\Wt_R|+\frac{a(m+1)}{m}\bigl(1-|\Jt|^2\bigr)\\
    &\quad+(m+1)mR^m\at^2\int_0^1t\,\Qt(t,\xt)^{\frac{m-1}{2}}\,dt .
  \end{aligned}
  \end{equation}
\end{lemma}

\begin{proof}[Proof outline]
  Set $F(t):=\prod_j(1-\at t\qt_j)$, so $F(0)=1$ and
  $F'(t)+m\at\tilde\mu_1F(t)=-\at^2t\sum_j\qt_j^2\prod_{k\ne j}(1-\at t\qt_k)$.
  Maclaurin's and Cauchy--Schwarz's inequalities on $b_k:=|1-\at t\qt_k|$ give
  $1\le|F(1)+m\at\tilde\mu_1\int_0^1F|+m\at^2\int_0^1t\,\Qt(t,\xt)^{(m-1)/2}\,dt$.
  Integrating $p'$ from $a$ to $0$ yields $nR^m\int_0^1F=(-1)^m\Jt$ and
  $nR^mF(1)=(-1)^m\bigl(\Jt+a(\prod_j\qt_j)E\bigr)$ with
  $E=\sum_j\prod_{k\ne j}z_k$, $n=m+1$. Comparing $z^{n-2}$ in $p'$ gives
  $\sum_j\bar z_j+\frac{nR}{m}\sum_j\overline{\qt_j}^{\,-1}=ma$, and the
  unit-disk defect bound
  $\bigl(\prod_r|\zeta_r|\bigr)\sum_r|\zeta_r^{-1}-\bar\zeta_r|\le 1-\prod_r|\zeta_r|^2$
  (by induction from $(1-r^2\Pi^2)-(\Pi(1-r^2)+r(1-\Pi^2))=(1-r)(1-\Pi)(1-r\Pi)\ge 0$)
  bounds the residual by $\frac{n}{m}(1-|\Jt|^2)$, whether or not $\prod_kz_k=0$.
  Multiplying by $nR^m$ yields~\eqref{eq:origin-raw} (\lean{origin_channel_exact}).
\end{proof}

\begin{lemma}[Tangent elimination]\label{lem:tangent}
  Let $A,B,x,y,P,\gamma$ be real numbers with $x^2+y^2\le 1$, $0\le P\le 1$,
  $A\ge 0$, $B\ge 0$, $A-B>0$, $\gamma\ge 0$ and $2\gamma\le A-B$. Then
  \begin{equation*}
    P\sqrt{(A-Bx)^2+(By)^2}+\gamma(1-P^2)
    \le(A-B)+\frac{AB(1-x)}{A-B}.
  \end{equation*}
\end{lemma}

\begin{proof}
  Call the right side $K$. Using $y^2\le 1-x^2$,
  $K^2-\bigl((A-Bx)^2+(By)^2\bigr)\ge\bigl(AB(1-x)/(A-B)\bigr)^2\ge 0$, so the
  radical is at most $K$. Then $K-PK-\gamma(1-P^2)=(1-P)(K-\gamma(1+P))\ge 0$
  because $K\ge A-B\ge 2\gamma$.
\end{proof}

Applying Lemma~\ref{lem:tangent} with $P=|\Jt|$, $\gamma=a(m+1)/m$, and
$(x,y)=(\xt,\yt)$ eliminates $\yt$ and $|\Jt|$ from~\eqref{eq:origin-raw} in
favor of $K_R(a,\xt):=(A-B)+AB(1-\xt)/(A-B)$.

\subsection{Proof of Theorems~\ref{thm:cubic} and~\ref{thm:sos}}
\emph{Cubic lower bound.} For $a\in(0,1)$ and $R(a)=1-\frac13a(1-a)$, suppose
every critical point of $p\in S_3(a)$ has $|w_j-a|\ge R$. Lemma~\ref{lem:polar}
($m=2$) and monotonicity give $1\le J_2(a;R):=\int_0^1(a+s_1t)^2\,dt$, whereas
\lean{cubic_polar_sos_identity} gives
\begin{equation*}
  36R^2(1-J_2)=(1-a^2)(1-a)^2\bigl((2a-3)^2+15\bigr)>0,
\end{equation*}
whose last factor has Bernstein control polygon $\val{cubic_bern}$ (minimum
$\val{cubic_bern_min}$). Thus $J_2<1$, contradicting Lemma~\ref{lem:polar} (with
strict inequality on $(0,1)$).

\emph{Cubic upper bound.} For $u(a)=(a^2-3)/4$,
$p_a(z)=(z-a)(z^2-2u(a)z+1)\in S_3(a)$ has conjugate critical points at common
squared distance $d(p_a,a)^2=(a^2-2au+1)/3=1-\frac{1-a}{6}(4+a-a^2)$. Any
admissible $c$ therefore satisfies
$c\le(4+a-a^2)/(6a(1+d(p_a,a)))\to 1/3$ as $a\to 1^-$
(\lean{cubic_sendov_gap_le_one_third}; at $a=\val{cubic_a}$,
$d^2=\val{cubic_d2}$, $R_{\mathrm{lo}}=\val{cubic_rlo}$,
$c\le\val{cubic_cup}\approx\val{cubic_cup_dec}$ via
\lean{cubic_sharpness_at_999_1000}). This proves Theorem~\ref{thm:cubic}.

\emph{Proof of Theorem~\ref{thm:sos}.} At $n=4$ and $R(a)=1-\frac16a(1-a)$,
Lemma~\ref{lem:polar} ($m=3$) gives
$1\le J_3(a;R):=\frac{(aR+1-a^2)^4-(aR)^4}{4R^3(1-a^2)}$, whereas
\lean{quartic_scalar_polar_sos_identity} gives
$1-J_3(a;R(a))=(1-a)^3P_6(a)/(216\,R(a)^3)$ with
\begin{equation*}
\begin{aligned}
  P_6(a)&=\val{p6_poly}\\
        &=\val{p6_rewrite}\ge\val{p6_floor}
\end{aligned}
\end{equation*}
on $[0,1]$ (\lean{quartic_P6_ge_89}; Bernstein minimum $\val{p6_bern_min}$),
forcing $J_3<1$ without computer search.

\begin{proposition}[Limit of the scalar method]\label{prop:j3sharp}
  For every $c>1/6$ there is $a_0<1$ such that
  $J_3\bigl(a;1-c\,a(1-a)\bigr)>1$ for all $a\in(a_0,1)$. Thus the scalar
  polar bound $J_3\le 1$ cannot certify any constant above $1/6$ in degree $4$.
\end{proposition}

\begin{proof}
  Setting $\varepsilon=1-a$, $R=1-c(1-\varepsilon)\varepsilon$, and
  $s_1=(1-a^2)/R$ yields $1-J_3=(\tfrac12-3c)\varepsilon^2+O(\varepsilon^3)<0$
  for $c>1/6$ and small $\varepsilon>0$.
\end{proof}

\subsection{Cohn's Inequality and the Golden-Quartic Identity}
To pass the quartic two-channel threshold $\val{c4_twoch}$, we add Cohn's
inequality~\cite{cohn1922} in the reciprocal coordinates~\eqref{eq:qtilde}.

\begin{lemma}[Cohn's second inequality]\label{lem:sc2}
  Let $m\ge 0$ and $z_1,\dots,z_m\in\cD$, and put $e_1=\sum_jz_j$,
  $e_{m-1}=\sum_j\prod_{k\ne j}z_k$ and $e_m=\prod_jz_j$, with empty sums $0$
  and empty products $1$. Then
  \begin{equation}\label{eq:sc2}
    |e_{m-1}-\overline{e_1}\,e_m|\le 1-|e_m|^2 .
  \end{equation}
\end{lemma}

\begin{proof}
  Because $e_{m-1}-\overline{e_1}e_m=\sum_j(\prod_{k\ne j}z_k)(1-|z_j|^2)$, its
  modulus is at most $S_m:=\sum_j(\prod_{k\ne j}r_k)(1-r_j^2)$ ($r_j=|z_j|$),
  which satisfies $S_m\le 1-\prod_jr_j^2$ by induction using
  $(1-r^2\Pi^2)-(rS_{m-1}+\Pi(1-r^2))\ge(1-r)(1-\Pi)(1-r\Pi)\ge 0$.
\end{proof}

\begin{lemma}[Golden-Quartic identity]\label{lem:golden}
  Let $a\in\mathbb{R}$ and $R>0$. Let $p=(z-a)\prod_{k=1}^{3}(z-z_k)$ with
  $|z_k|\le 1$, and $p'=4\prod_{j=1}^{3}(z-w_j)$ with $|w_j-a|\ge R$. Put
  $q_j=R/(a-w_j)$, $\mu_1=\frac13(q_1+q_2+q_3)$,
  $\mu_2=\frac13(q_1q_2+q_2q_3+q_3q_1)$, $\Pi=q_1q_2q_3$, and
  \begin{equation}\label{eq:golden-polys}
  \begin{aligned}
    \Jt&=4R^3-6aR^2\mu_1+4a^2R\mu_2-a^3\Pi,\\
    E&=6R^2\mu_1-8aR\mu_2+3a^2\Pi,\\
    C&=3a\,\overline{\Pi}-4R\,\overline{\mu_2}.
  \end{aligned}
  \end{equation}
  Then
  \begin{equation}\label{eq:golden-ineq}
    \bigl|\overline{\Pi}\,E+C\,\Jt\bigr|\le|\Pi|^2-|\Jt|^2 .
  \end{equation}
\end{lemma}

\begin{proof}
  Write $Q(z)=p(z)/(z-a)=z^3-e_1z^2+e_2z-e_3$ and $\sigma_k=e_k(\delta_1,\delta_2,\delta_3)$
  for $\delta_j=w_j-a=-R/q_j$. Integrating $p'(a+u)$ from $0$ to $u=z-a$ and
  dividing by $u$ gives $Q(a+u)=u^3-\frac43\sigma_1u^2+2\sigma_2u-4\sigma_3$.
  Evaluating at $u=-a$ yields $e_1=3a+\frac43\sigma_1$,
  $e_2=3a^2+\frac83a\sigma_1+2\sigma_2$, and
  $e_3=a^3+\frac43a^2\sigma_1+2a\sigma_2+4\sigma_3$. Substituting
  $\Pi\sigma_3=-R^3$, $\Pi\sigma_2=3R^2\mu_1$, and $\Pi\sigma_1=-3R\mu_2$ gives
  $\Jt=-\Pi e_3$, $E=\Pi e_2$, and $C=\overline{\Pi}\,\overline{e_1}$, so
  multiplying~\eqref{eq:sc2} ($m=3$) by $|\Pi|^2$ yields~\eqref{eq:golden-ineq}.
\end{proof}

\begin{lemma}[Polar secant majorant]\label{lem:secant}
  Let $0<a<1$, $R>0$ and $-1\le\xt\le 1$, and suppose
  $\int_0^1P_R(t,\xt)^{3/2}\,dt\ge 1$. Then
  \begin{equation}\label{eq:secant-int}
  \begin{aligned}
    12R^3(1-a^3)&\le 18a^2R^2(1-a^2)\xt+3(1-a^2)^3\\
    &\quad+12aR(1-a^2)^2\bigl(\xt+\tfrac23(1-\xt)^2\bigr).
  \end{aligned}
  \end{equation}
\end{lemma}

\begin{proof}
  Write $P_R(t,\xt)=A(t)^2-\delta(t)$ with $A(t)=a+s_1t\ge a>0$ and
  $\delta(t)=2as_1(1-\xt)t\in[0,A^2]$. Because
  $(A^3-\tfrac32A\delta+\frac{\delta^2}{2A})^2-(A^2-\delta)^3=(\frac{\delta(A^2-\delta)}{2A})^2$
  and $A^3-\tfrac32A\delta+\frac{\delta^2}{2A}=\frac{A}{2}(A^2-\delta)+\frac{(A^2-\delta)^2}{2A}\ge 0$,
  we get $(A^2-\delta)^{3/2}\le A^3-\frac32A\delta+\frac{\delta^2}{2A}$
  (\lean{rpow_three_halves_secant_le}). Bounding $1/(2A)\le 1/(2a)$, integrating
  over $[0,1]$, and multiplying by $12R^3$ gives~\eqref{eq:secant-int}.
\end{proof}

\begin{proposition}[Two channels are not enough]\label{prop:defeat}
  The rationals satisfy
  $\val{c4_borcea}<\val{c4_twoch}<\val{miller_c}<\val{c4_lo}$. Moreover, for
  each $c\in\{\val{miller_c},\val{c4_lo}\}$, put $a=\val{defeat_a}$,
  $\xt=\val{defeat_xt}$, $R=1-c\,a(1-a)$, $s_1=(1-a^2)/R$, $A=3a^2+1$,
  $B=a(4R-3/R)$, $w=A^2-2AB\xt+B^2$, $\at=a/R$ and
  $\rho=4R^3-12Ra^2\bigl(\frac12-\frac23\at\xt+\frac14\at^2\bigr)$. Then
  $\bigl((a+s_1\xt)^4-a^4\bigr)/(4s_1\xt)>1$, and $\rho\le 0$ or $\rho^2<w$.
\end{proposition}

Since $P_R(t,\xt)\ge(a+s_1\xt t)^2$, Proposition~\ref{prop:defeat} certifies
both channels simultaneously at $c=\val{c4_lo}$ with $|\Jt|=|\tilde\mu_1|=1$,
at $\varepsilon=1-a=\val{defeat_eps}$ and $\xi=(1-\xt)/\varepsilon=\val{defeat_xi}$
between the boundary slopes $\xi_{\mathrm{orig}}=\val{xi_orig4}$ and
$\xi_{\mathrm{pol}}=\val{xi_pol4}$ of Proposition~\ref{prop:slopes}.

\subsection{Proof of Theorem~\ref{thm:quartic}}\label{sec:quartic-proof}
The upper bound is \lean{miller_upper_n4} (Section~\ref{sec:witnesses}). For the
lower bound, fix $c=\val{c4_lo}$, $R(a)=1-c\,a(1-a)$, and suppose $p\in S_4(a)$
($0<a<1$) has no critical point within $R(a)$ of $a$. Write $\qt_j=1-u_j$ with
$u_j=\alpha_j+i\beta_j$. From $|\qt_j|\le 1$, $\alpha_j\ge 0$,
$|u_j|^2\le 2\alpha_j$, $\sum_j\alpha_j=3d$ ($d:=1-\xt\ge 0$),
$\sum_j\beta_j=-3\yt$ ($\yt^2\le 2d$), and $\sum_j|u_j|^2\le 6d$. Setting
$U_1=3d-3i\yt$, $V_2=\sum_{j<k}u_ju_k$, and $U_3=u_1u_2u_3$ gives
$\Pi=1-U_1+V_2-U_3$, $|U_3|\le(2d)^{3/2}$ by AM--GM,
\begin{equation*}
\begin{aligned}
  \Rea V_2&\in\bigl[-3\yt^2,\;3d+3d^2\bigr],\\
  \Ima V_2&=-9d\yt-\sum_j\alpha_j\beta_j,\qquad
  \Bigl|\sum_j\alpha_j\beta_j\Bigr|\le 3d\sqrt{6d},
\end{aligned}
\end{equation*}
and makes $\Jt,E,C$ affine in $U_1,V_2,U_3$ (or conjugates) over $\mathbb{Q}[a]$.

We partition $[0,1]$ into the \valword{q4_pieces} rational intervals of
Table~\ref{tab:quartic-pieces} (Figure~\ref{fig:quartic}) with affine cuts
$\xt_i(a)=x_{i,0}+x_{i,1}a$. Whenever $\xt\le\xt_i(a)$, monotonicity of the
polar integral and Lemma~\ref{lem:secant} at $\xt_i$ give a polynomial
inequality refuted by a Bernstein check. For $\xt\ge\xt_i(a)$:
\begin{itemize}
  \item \emph{Piece~1 ($[0,\val{q4_first_cut}]$, polar only):} $\xt_1=1$ covers
    all $\xt\in[-1,1]$ (Bernstein minimum $\val{q4_first_polar_min}$).
  \item \emph{Pieces~2--4 ($[\val{q4_first_cut},\val{q4_golden_cut}]$, polar
    and origin):} Lemmas~\ref{lem:origin}--\ref{lem:tangent} rule out
    $\xt\ge\xt_i(a)$ via
    $4R^3>K_R(a,\xt_i)+12Ra^2(\frac12-\frac23\at\xt_i+\frac14\at^2)$, together
    with Bernstein-certified side conditions $4R^2-3>0$, $D:=R(A-B)>0$, and
    $3D-8aR>0$.
  \item \emph{Pieces~5--12 ($[\val{q4_golden_cut},1]$, polar and
    Golden-Quartic):} Setting $d_i(a)=1-\xt_i(a)$ and rational caps
    $M_{6d}^2\ge 6d_i(a)$, $M_{2d}^2\ge 2d_i(a)$ eliminates square roots via
    $\sqrt{6d}\le M_{6d}$ and $(2d)^{3/2}\le 2M_{2d}d$. Split on $v:=|\yt|$ at
    $\frac{3}{10}(1-a)$:
    (i)~\emph{Case~2 ($0\le v\le\frac{3}{10}(1-a)$):} \eqref{eq:golden-ineq}
    forces $(|\Pi|^2-|\Jt|^2)+\Rea(\overline\Pi E+C\Jt)\ge 0$, bounded above by
    a convex quadratic in $\Rea V_2$ whose endpoint values at $d=\lambda d_i(a)$
    ($\lambda\in[0,1]$) are certified negative in Bernstein form.
    (ii)~\emph{Case~1 ($\frac{3}{10}(1-a)<v\le M_{2d}$):} $|\Pi|\le 1$, a
    positive lower bound on $\Rea\Jt$, monotone envelopes on $[0,d_i(a)]$, and
    certified slope signs force $0\le P_0(a)-P_1(a)v+P_2(a)v^2$ ($P_2>0$),
    refuted at both endpoints $v\in\{\frac{3}{10}(1-a),M_{2d}\}$.
\end{itemize}
On Piece~12, $(1-a)^2$ is factored from the polar margin (minimum
$\val{q4_last_polar_min}$) and $(1-a)$ from the lower Case~1 and Case~2 margins
(Case~2 minimum $\val{q4_last_case2_min}$). In total,
$\val{q4_polar_only}+\val{q4_polar_origin}\cdot\val{q4_checks_origin}+\val{q4_polar_golden}\cdot\val{q4_checks_golden}=\val{q4_checks}$
Bernstein checks run via \texttt{decide} in \lean{quartic_sendov_gap_31_100}:
$\val{q4_checks_pos}$ have strictly positive minima, while the remaining
\valword{q4_checks_zero} (Case~1 negated linear and quadratic slope coefficients
on Piece~12) have minimum $0$ and are verified nonnegative, proving
Theorem~\ref{thm:quartic}.

\begin{table*}[t]
  \centering
  \caption{The \valword{q4_pieces} pieces of the proof of $c_4\ge\val{c4_lo}$ and smallest Bernstein coefficients.}
  \label{tab:quartic-pieces}
  \compacttab\setlength{\tabcolsep}{2.8pt}
  \fittab{\begin{tabular}{@{}rlllrrrr@{}}
    \hcstoprule
    \textbf{Piece} & \textbf{Interval} & \textbf{Channels} & \textbf{Cut $\xt_i(a)$} & \textbf{Caps $(M_{6d},M_{2d})$} & \textbf{Polar} & \textbf{Origin / Case~1} & \textbf{Case~2} \\
    \midrule
\valtable{quartic_pieces}
    \hcsbottomrule
  \end{tabular}}
  \tabnote{Minima rounded to four significant figures; exact rationals are
    kernel-checked. On Piece~12 the polar margin is divided by $(1-a)^2$, and
    the Case~1 margin at $v=\frac{3}{10}(1-a)$ and Case~2 margins by $(1-a)$,
    before checking.}
\end{table*}

\begin{figure*}[t]
  \centering
  \includegraphics[width=0.88\textwidth]{figures/quartic_golden_certificate.png}
  \caption{Quartic certificate at $c=\val{c4_lo}$. (a)~Cuts $\xt_i(a)$ across
    all \valword{q4_pieces} pieces and the redundant Gauss--Lucas cut $\xgl$
    (Theorem~\ref{thm:gl}). (b)~Near $a=1$ ($\varepsilon=1-a$, $d=1-\xt$): the
    exact finite-$\varepsilon$ region (shaded) where~\eqref{eq:polar}
    and~\eqref{eq:origin-raw} ($|\Jt|=|\tilde\mu_1|=1$) hold simultaneously
    closes before the right edge, tangent to limiting slopes
    $\xi_{\mathrm{orig}}=\val{xi_orig4}$ and $\xi_{\mathrm{pol}}=\val{xi_pol4}$
    (Proposition~\ref{prop:slopes}); Proposition~\ref{prop:defeat} lies inside,
    while the Golden-Quartic cuts lie strictly above. (c)~Smallest Bernstein
    coefficients of the channel margins (log scale): $\val{q4_checks_pos}$ of
    $\val{q4_checks}$ checks are strictly positive, and the
    \valword{q4_checks_zero} Piece~12 slope coefficients have minimum $0$
    (checked nonnegative).}
  \label{fig:quartic}
\end{figure*}

% ===========================================================================
\section{Exact Witnesses and the Refutation of Miller's Constant}\label{sec:witnesses}
% ===========================================================================

To replace floating-point evidence~\cite{miller2025} with rigorous upper bounds,
prescribe critical points $w_1,\dots,w_K\in\mathbb{Q}[i]$ with multiplicities
$m_r\ge 1$ ($\sum_rm_r=n-1$) and a rational basepoint $a\in(0,1)$, and integrate:
\begin{equation}\label{eq:antideriv}
  p(z):=\int_a^z n\prod_{r=1}^K(w-w_r)^{m_r}\,dw\in\mathbb{Q}[i][z].
\end{equation}
Then $p$ is monic with $p(a)=0$ and critical points $w_r$. If every zero of $p$
lies in $\cD$ and rational $R_{\mathrm{lo}}>0$ satisfies
$R_{\mathrm{lo}}^2\le\min_r|w_r-a|^2$, then $p\in S_n(a)$ and every admissible
$c$ obeys
\begin{equation}\label{eq:upper-formula}
  c\le\frac{1-R_{\mathrm{lo}}}{a(1-a)} .
\end{equation}

\subsection{The Schur--Cohn Step in the Lean Kernel}
To certify that all zeros lie in $|z|<1$, we apply the Schur--Cohn
reduction~\cite{schur1917,schur1918,cohn1922} (Cohn, p.~112; Schur's unit-disk
criterion in Part~II), writing
$p^{\ast}_d(z):=\sum_{k=0}^d\overline{p_{d-k}}\,z^k$.

\begin{proposition}[Schur--Cohn step]\label{prop:sc-step}
  Let $d\ge 1$, let $p\in\mathbb{C}[z]$ have degree at most $d$ with
  $|p_0|<|p_d|$, and let $q\in\mathbb{C}[z]$ satisfy
  $z\,q(z)=\overline{p_d}\,p(z)-p_0\,p^{\ast}_d(z)$. If every zero of $q$ lies
  in the open disk $|z|<1$, then every zero of $p$ lies in $|z|<1$.
\end{proposition}

\begin{proof}[Proof outline]
  For $t\in[0,1]$, $P_t(z):=\overline{p_d}\,p(z)-t\,p_0\,p^{\ast}_d(z)$ has
  leading coefficient $|p_d|^2-t|p_0|^2>0$, so its degree stays $d$ and its
  zeros remain in a fixed disk. On $|z|=1$, $|p^{\ast}_d|=|p|$, so no zero
  crosses the circle for $t<1$, while $P_1=zq$ has all zeros in $|z|<1$. By
  compactness and the maximum modulus principle on $1/P_t$, the set of $t$ with
  all zeros of $P_t$ in $|z|<1$ is nonempty, open, and closed in $[0,1]$, hence
  contains $t=0$ where $P_0=\overline{p_d}\,p$ (\lean{schurCohn_step_open_disk}).
\end{proof}

To execute Proposition~\ref{prop:sc-step} up to degree $30$ by \texttt{decide},
we clear denominators to $\mathbb{Z}[i][z]$ with positive real leading
coefficient and apply Bareiss-style fraction-free scaling~\cite{bareiss1968},
dividing $\overline{p_d}\,p-p_0\,p^{\ast}_d$ exactly by $z$ and the previous
leading norm until reaching a nonzero constant.

\subsection{The Certified Witnesses and Companion Certificates}\label{sec:companion}
Table~\ref{tab:witnesses} and Figure~\ref{fig:witnesses} summarize all
\valword{wit_count} kernel-checked witnesses (\valword{wit_real_count} with real
coefficients). At $n=4$ ($a=\val{n4_a}$), three simple critical points certify
$c_4\le\val{c4_up}\approx\val{c4_up_dec}$ (upper half of
Theorem~\ref{thm:quartic}; Miller's expansion gives $c_4\le 1/3$ as $a\to 1^-$).
At $n=5$ ($a=\val{n5_a}$), $c_5\le\val{c5_up}\approx\val{c5_up_dec}<1/3$ proves
Theorem~\ref{thm:onethird} by a finite witness (Miller's expansion gives
$c_5\le 3/10$), and at $n=11$ a $3$-critical-point witness gives
$c_{11}\le\val{c11_up}\approx\val{c11_up_dec}$ (improving the companion Python witness $\val{c11_old}\approx\val{c11_old_dec}$). At $n=12$, non-conjugate critical
points $\val{n12qi_w1}$ (simple) and $\val{n12qi_w2}$ (multiplicity
\valword{n12qi_m2}) yield a polynomial with nonreal coefficients certifying
$c_{12}\le\val{c12qi_up}\approx\val{c12qi_up_dec}$ (Theorem~\ref{thm:nonreal}).
Finally, clustered interior critical points at $n=25$ and $n=30$ certify
$c_{25}\le\val{c25_up}\approx\val{c25_up_dec}$ and
$c_{30}\le\val{c30_up}\approx\val{c30_up_dec}<\val{miller_c}$, establishing
Theorems~\ref{thm:miller2004} and~\ref{thm:separation}. Across
Table~\ref{tab:witnesses}, the \valword{wit_below_third_count} degrees
$\val{wit_below_third}$ fall below $1/3$ and $\val{wit_below_310}$ fall below
$\val{miller_c}$.

\begin{table*}[t]
  \centering
  \caption{The \valword{wit_count} exact witnesses behind Theorems~\ref{thm:quartic}--\ref{thm:nonreal}.}
  \label{tab:witnesses}
  \compacttab
  \fittab{\begin{tabular}{@{}rlrrrrcc@{}}
    \hcstoprule
    \textbf{Degree} & \textbf{Critical points (multiplicities)} & \textbf{Basepoint $a$} & \textbf{Radius $R_{\mathrm{lo}}$} & \textbf{Bound on $c_n$} & \textbf{Decimal} & \textbf{Below $1/3$} & \textbf{Below $\val{miller_c}$} \\
    \midrule
\valtable{witnesses}
    \hcsbottomrule
  \end{tabular}}
  \tabnote{Each row is kernel-checked (\lean{miller_upper_n4}--\lean{miller_upper_n30}
    and \lean{miller_nonconj_qi_n12} for $12_{\mathbb{Q}[i]}$); fractions are
    exact and decimals rounded.}
\end{table*}

\begin{figure*}[t]
  \centering
  \includegraphics[width=0.78\textwidth]{figures/schur_cohn_witnesses.png}
  \caption{Certified bounds and witness geometry. (a)~Bounds on $c_n$ for
    $2\le n\le 30$: $c_2=1/2$~\cite{miller2004}, $c_3=1/3$
    (Theorem~\ref{thm:cubic}), quartic window (Theorem~\ref{thm:quartic}),
    Table~\ref{tab:witnesses} upper bounds, companion lower bounds
    (Proposition~\ref{prop:companion}), two-channel ceiling
    (Theorem~\ref{thm:twoch}), and $1/n$ (Proposition~\ref{prop:borcea},
    Theorem~\ref{thm:borceacap}). (b)~Nonreal $n=12$ witness
    (Theorem~\ref{thm:nonreal}). (c)~Degree-$30$ witness zeros, critical points,
    and exclusion disk. (d)~Centre window endpoints $1/n$ and
    $\lfloor\log_3(n/2)\rfloor/(2n)$ (Theorems~\ref{thm:window}--\ref{thm:logwindow}).}
  \label{fig:witnesses}
\end{figure*}

Outside the Lean kernel, a companion exact-arithmetic Python checker verifies
two additional families.

\begin{proposition}[Companion certificates]\label{prop:companion}
  The constant $\val{m1_c4}$ is admissible for degree $4$, and $1/n$ is
  admissible for every degree $n$ with $5\le n\le 20$.
\end{proposition}

Combining Lemmas~\ref{lem:polar}--\ref{lem:origin} with Cauchy--Schwarz (even
$n$) and secant (odd $n$) majorants, the checker certifies $\val{m1_pieces}$
affine pieces and $\val{m1_boxes}$ Bernstein boxes across \valword{m1_degrees}
degrees (\valword{m1_c4_boxes} boxes at $n=4$); Theorem~\ref{thm:quartic}
supersedes $n=4$ and Proposition~\ref{prop:borcea} gives $1/n$ conditionally on
Borcea's variance theorem. It also records auxiliary $3$-critical-point bounds
$c_7\le\val{aux_c7}$, $c_9\le\val{aux_c9}$, $c_{10}\le\val{aux_c10}$,
unit-circle bounds $c_9\le\val{pyth_c9}$, $c_{10}\le\val{pyth_c10}$,
$c_{11}\le\val{pyth_c11}$, scalar polar failure at $n=6$
($J_5(9/10;1)=\val{j5_value}>1$), and a degree-$9$ lune/modulus-product
barrier~\cite{meirsharma1969} at $a=\val{lune_a}$ ($\sigma=\val{lune_sigma}$,
$\val{lune_lhs}<\val{lune_rhs}$).

% ===========================================================================
\section{Structural Barriers and Centre Windows}\label{sec:barriers}
% ===========================================================================

\subsection{The Two-Channel Ceiling and Gauss--Lucas Redundancy}
Let $n\ge 4$, $m=n-1$, $a=1-\varepsilon$, $R=1-c\,a(1-a)$, and
$\xt=1-\xi\varepsilon$ ($\xi>0$). For the polar channel,
$P_R(t,\xt)\ge(a+s_1\xt t)^2$ gives
\begin{multline*}
  \int_0^1P_R(t,\xt)^{m/2}\,dt\ge\frac{(a+s_1\xt)^n-a^n}{ns_1\xt}\\
  =1+\frac m2\Bigl(2c-1-2\xi+\frac{m-1}{3}\Bigr)\varepsilon^2+O(\varepsilon^3),
\end{multline*}
exceeding $1$ for small $\varepsilon>0$ when
$0<\xi<\xi_{\mathrm{pol}}(n,c):=c+\frac{n-5}{6}$. For the origin channel,
writing $\Qt=(1-\at t)^2+2\at(1-\xt)t$ yields
$\Qt^{(m-1)/2}\ge(1-\at t)^{n-2}+(n-2)\at(1-\xt)t(1-\at t)^{n-4}$. With
$|\Jt|=|\tilde\mu_1|=1$, the slack in~\eqref{eq:origin-raw} has leading term
$\bigl[n^2c-(2m-1)+\frac{n(3m-2)}{m(m-2)}\xi\bigr]\varepsilon$, positive when
$\xi>\xi_{\mathrm{orig}}(n,c):=\frac{(2n-3-n^2c)(n-1)(n-3)}{n(3n-5)}$.

\begin{proposition}[Slope crossing]\label{prop:slopes}
  For every integer $n\ge 3$ and real $c$,
  $\xi_{\mathrm{orig}}(n,c)<\xi_{\mathrm{pol}}(n,c)$ if and only if
  $\ctwo_n<c$.
\end{proposition}

\begin{proof}
  Clearing the positive denominator $6n(3n-5)$ makes both sides linear in $c$
  with unique crossing $\ctwo_n$ (\lean{xiOrig_lt_xiPol_iff}).
\end{proof}

\begin{proof}[Proof of Theorem~\ref{thm:twoch}]
  Direct evaluation gives $\ctwo_3=1/3$ and $\ctwo_4=\val{c4_twoch}$. Setting
  $t=n-3\ge 0$,
  \begin{equation*}
  \begin{aligned}
    &3\cdot 6n(n^3-4n^2+6n-5)-2n(n-2)(9n^2-28n+27)\\
    &\qquad=2n(\val{twoch_gap_poly})>0,
  \end{aligned}
  \end{equation*}
  proving $\ctwo_n<3/(2n)$ (\lean{twoChannelBdryThreshold_lt_three_over_two_n})
  and $\ctwo_n=\frac{3}{2n}-\frac{5}{3n^2}+O(n^{-3})$. Our script verifies both
  for all \valword{twoch_n_checked} degrees $3\le n\le 100$.
\end{proof}

\begin{proposition}[Two-channel feasibility]\label{prop:feasible}
  Let $n\ge 4$ and $\ctwo_n<c\le 1$, and put
  $\xi=\frac12\bigl(\max(0,\xi_{\mathrm{orig}}(n,c))+\xi_{\mathrm{pol}}(n,c)\bigr)$.
  Then there is $\varepsilon_0>0$ such that for every
  $\varepsilon\in(0,\varepsilon_0)$ the point $(a,\xt)=(1-\varepsilon,1-\xi\varepsilon)$
  satisfies the polar inequality~\eqref{eq:polar} and the origin
  inequality~\eqref{eq:origin-raw} with $|\Jt|=1$ and $|\tilde\mu_1|=1$.
\end{proposition}

\begin{proof}
  By Proposition~\ref{prop:slopes}, $\xi_{\mathrm{orig}}<\xi_{\mathrm{pol}}$,
  and $\xi_{\mathrm{pol}}>0$ (for $n=4$, $c>\ctwo_4=\val{c4_twoch}>1/6$). Thus
  $\max(0,\xi_{\mathrm{orig}})<\xi<\xi_{\mathrm{pol}}$, making both leading
  coefficients positive and certifying both inequalities for small
  $\varepsilon>0$.
\end{proof}

Our script independently checks $c=\ctwo_n+1/(100n^2)$ and
$\varepsilon=1/(20000n^2)$ across Table~\ref{tab:barriers}. At any fixed
interior $a\in(0,1)$ with $a<R<1$, the witness $\tilde\mu_1=1, |\Jt|=1$ ($\xt=1$)
also satisfies both channels for large $n$: since
$nR^2-R-(n-1)=(R-1)(nR+n-1)<0$, we have $B<a$ and
$|\Wt_R|=A-B>(n-1)a^2+1-a$, growing linearly while $nR^{n-1}\to 0$; meanwhile
$P_R(t,1)=(a+s_1t)^2$ gives polar integral $((a+s_1)^n-a^n)/(ns_1)\to\infty$
since $a+s_1>a+1-a^2>1$. At $a=1/2$, $c=\val{collapse_c}$, $n=100$,
$100\,(\val{collapse_R})^{99}<\val{collapse_rhs}<A-B$ and the polar integral
exceeds $\val{collapse_polar_lb}$.

\begin{proof}[Proof of Theorem~\ref{thm:gl}]
  For $p\in S_n(a)$, Gauss--Lucas puts each critical point $w_j$ in the zeros'
  convex hull, hence in $\cD$ by convexity (\lean{gauss_lucas_unit_disk}), so
  $|w_j|\le 1$. With $|a-w_j|\ge R$,
  $|w_j|^2=a^2-2a\Rea(a-w_j)+|a-w_j|^2$ gives $\xt\ge\xgl(a,R)$. Because
  $2a\,\xgl=R-s_1$, \lean{polarQuad_at_xtGL} gives
  $P_R(t,\xgl)=1-(1-a^2)(1-t)-s_1^2t(1-t)<1$ on $[0,1)$, hence
  $\int_0^1P_R(t,\xgl)^{m/2}\,dt<1$ and monotonicity forces $\xt>\xgl(a,R)$
  (\lean{polar_strictly_implies_gt_xtGL}).
\end{proof}

\subsection{Cohn's Inequality on a Single Cluster and the Variance Cap}
For the extremal single-cluster polynomial $p(z)=(z+\alpha)^n-R^n$
($\alpha=R-a$), $Q(z)=p(z)/(z-a)$ satisfies $Q(0)=Q_0$, $Q'(0)=Q_1$, and zero
sum $E_1$, so Lemma~\ref{lem:sc2} forces $M_n(c,\varepsilon)\ge 0$ whenever
$p\in S_n(a)$ (\lean{sc2SingleClusterMargin_nonneg_of_unit_disk}).

\begin{proof}[Proof of Theorem~\ref{thm:sc2}]
  With $a=1-\varepsilon$ and $\alpha=(1-c)\varepsilon+c\varepsilon^2$, $n\ge 4$
  gives $\alpha^{n-1},\alpha^n=O(\varepsilon^3)$, whence
  $Q_0=1+(1-nc)\varepsilon+O(\varepsilon^2)$,
  $Q_1=1+(2-nc)\varepsilon+O(\varepsilon^2)$, and
  $E_1=-1-(n(1-c)-1)\varepsilon+O(\varepsilon^2)$. For $c<1/2$,
  $1-Q_0^2=(2nc-2)\varepsilon+O(\varepsilon^2)$ and
  $|Q_1+E_1Q_0|=((n-2)-nc)\varepsilon+O(\varepsilon^2)$, giving
  $M_n(c,\varepsilon)=(3c-1)n\varepsilon+O(\varepsilon^2)$
  (\lean{sc2SingleClusterMargin_tendsto_slope}).
\end{proof}

\begin{corollary}[Single-cluster elimination]\label{cor:sc2}
  Let $n\ge 4$ and $c<1/3$. There is $\varepsilon_0>0$ such that for every
  $\varepsilon\in(0,\varepsilon_0)$ the polynomial
  $(z+R-a)^n-R^n$ with $a=1-\varepsilon$ and $R=1-c(1-\varepsilon)\varepsilon$
  does not belong to $S_n(1-\varepsilon)$.
\end{corollary}

\begin{proof}
  Theorem~\ref{thm:sc2} makes $M_n<0$ for small $\varepsilon>0$, contradicting
  Lemma~\ref{lem:sc2} (\lean{sc2_single_cluster_eliminates_below_one_third});
  for $\varepsilon<1$ this means some zero lies outside $\cD$.
\end{proof}

Table~\ref{tab:barriers} confirms the $M_n$ sign flip between
$c=\val{sc2_lo}$ and $\val{sc2_hi}$ at $a=1-1/(2000n^2)$; direct root
location already forces a zero outside $\cD$ for $c<1/3$ (and $c<1/2$ for
even $n$), so Theorem~\ref{thm:sc2} isolates Cohn's inequality alone.

\begin{table}[t]
  \centering
  \caption{Two-channel ceiling $\ctwo_n$ vs.\ $3/(2n)$ and signs of $M_n$ at $c=\val{sc2_lo}$ and $\val{sc2_hi}$.}
  \label{tab:barriers}
  \smalltab
  \begin{tabular}{@{}rrrrcc@{}}
    \hcstoprule
    $n$ & $\ctwo_n$ & Decimal & $3/(2n)$ & $M_n$, $\val{sc2_lo}$ & $M_n$, $\val{sc2_hi}$ \\
    \midrule
\valtable{barriers}
    \hcsbottomrule
  \end{tabular}
\end{table}

\begin{proof}[Proof of Theorem~\ref{thm:borceacap}]
  The quadratic factors of $P_{n,a}$ have negative discriminant and constant
  term $1$, so all zeros other than $a$ lie on the unit circle and
  $P_{n,a}\in S_n(a)$ (\lean{borceaCapPoly_hasUnitDiskRoots}). The zeros sum to
  $0$ for both parities, giving $\sigma_2(P_{n,a})^2=1-(1-a^2)/n$
  (\lean{borceaCapRoots_twoVarianceSq}), so
  $(1-\sigma_2(P_{n,a}))/(a(1-a))\to 1/n$ as $a\to 1^-$ and $c>1/n$ fails near
  $1$ (\lean{borcea_two_variance_cannot_exceed_inv_n}).
\end{proof}

\begin{proposition}[Variance implies $1/n$]\label{prop:borcea}
  Let $n\ge 2$, and assume that for every $a\in[0,1]$, every $p\in S_n(a)$ and
  every listing $z_1,\dots,z_n$ of the zeros of $p$, some critical point
  $\zeta$ of $p$ satisfies $|\zeta-a|^2\le\sigma_2(z)^2$. Then $1/n$ is
  admissible for degree $n$.
\end{proposition}

\begin{proof}
  The bound $\sigma_2(z)^2\le 1-(1-a^2)/n$ (\lean{rootTwoVarianceSq_le}) and
  \eqref{eq:borcea-3line} (\lean{borcea_algebraic_identity}) give
  $|\zeta-a|\le 1-a(1-a)/n$ (\lean{borcea_two_variance_implies_inv_n}).
\end{proof}
The variance theorem~\cite{bouthatfallat2026,zhang2026borcea} enters as a
hypothesis, not an axiom; Borcea's $1$-variance case is unexamined.

\subsection{Centre Windows}
\begin{proof}[Proof of Theorem~\ref{thm:window}]
  Degree $n=2$ is \lean{quadratic_sendov_gap_half}, and $a=0$ is the endpoint
  bound. For $0<a\le 1/n$ and $R=1-\frac12a(1-a)$, Lemma~\ref{lem:polar} reduces
  the claim to $J_{n-1}(a;R)=((a+s_1)^n-a^n)/(ns_1)<1$. Exact Bernstein checks
  settle $n\in\{3,4\}$ (minima $\val{win3_min}$, $\val{win4_min}$). For
  $n\ge 5$, $R>(2n-1)/(2n)$ yields $a+s_1<1+\frac{3}{2n-1}$ and
  $ns_1>n-1/n$. At $n=5$, $(\val{win5_base})^5=\val{win5_lhs}<\val{win5_rhs}$.
  For $n\ge 6$, $3/(2n-1)<5/(3n)$, so
  $(1+\frac{3}{2n-1})^n<\sum_{j=0}^{3}\frac{(5/3)^j}{j!}+\frac{(5/3)^4}{24}\sum_{r\ge 0}3^{-r}=\val{win_series}<\val{win_series_rhs}\le n-1/n$,
  giving $J_{n-1}<(a+s_1)^n/(ns_1)<1$ (\lean{center_window_inv_n}).
\end{proof}

\begin{proof}[Proof of Theorem~\ref{thm:logwindow}]
  The endpoint bound covers $a=0$. For $0<a\le k/(2n)$ ($k=k_n\ge 1$,
  $2\cdot 3^k\le n$), $k\le 3^{k-1}$ gives $a\le 1/12$, $1-a^2>35/36$, and
  $R\ge 1-a/2$, so $a+s_1\le(1+a)/(1-a/2)<1+2a\le 1+k/n\le(1+1/n)^k$ by
  Bernoulli's inequality; thus
  $(a+s_1)^n\le[(1+1/n)^n]^k<3^k\le n/2<\frac{35}{36}n<ns_1$, giving
  $J_{n-1}<\val{win_J_bound}<1$ (\lean{center_window_log},
  \lean{center_window_nat_log}).
\end{proof}

\begin{table}[!ht]
  \centering
  \caption{Logarithmic window at $n=2\cdot 3^k$ ($k\le\val{win_last_k}$): $a=k_n/(2n)$ and $J_{n-1}$ ($\val{win_last_J}<\val{win_J_bound}$ at $n=486$).}
  \label{tab:logwindows}
  \smalltab
  \begin{tabular}{@{}rrrr@{}}
    \hcstoprule
    $n$ & $k_n$ & $a=k_n/(2n)$ & $J_{n-1}(a;R)$ \\
    \midrule
\valtable{log_windows}
    \hcsbottomrule
  \end{tabular}
\end{table}

\begin{proposition}[Quarter window]\label{prop:quarter}
  Let $n\ge 3$ and $0\le a\le 1/(2n)$. Then $r_n(a)\le 1-1/(3n)$, and in
  particular $r_n(a)<1-1/(4n)$.
\end{proposition}

\begin{proof}
  Set $R_1=1-1/(3n)=1-1/(4n)-\delta_n$ ($\delta_n=1/(12n)>0$). Every
  $p\in S_n(a)$ has a critical point strictly inside radius $R_1$, so
  $r_n(a)\le R_1$: at $a=0$, $e^x\ge 1+x$ gives
  $n^{-1/(n-1)}\le(n-1)/(n-1+\ln n)<R_1$ because $(3n-1)\ln n>n-1$ for $n\ge 3$.
  For $0<a\le 1/(2n)$, $1/R_1=1+1/(3n-1)$ gives
  $a+s_1\le\frac{1}{2n}+1+\frac{1}{3n-1}<1+\frac1n$, so $(a+s_1)^n<3$, while
  $ns_1\ge\val{quarter_n3}>3$ at $n=3$ ($1-a^2\ge 35/36, R_1=8/9$) and
  $ns_1\ge n-1/(4n)\ge\val{quarter_n4}>3$ for $n\ge 4$. Hence
  $J_{n-1}(a;R_1)<1$, contradicting Lemma~\ref{lem:polar} if every critical
  point had $|w_j-a|\ge R_1$ (checked exactly at $a=\frac1{2n}$, $3\le n\le 100$).
\end{proof}

\tbFullTrustBoundarySection

% ===========================================================================
\section{Discussion, Use of AI, and Reproducibility}\label{sec:closing}
% ===========================================================================

\subsection{Prior-Work Read Depth and Open Problems}
We read~\cite{miller2004,miller2005,miller2025} (citing arXiv numbering for 2005
and 2025), \cite{cohn1922,rubinstein1968,goodman1969,meirsharma1969,schmeisser1969,rahman1972,bojanov1985,tao2026sendov},
and Mazur's ProofAtlas manuscript in full; the cited sections and derivations
of~\cite{schur1917,schur1918,haymanlingham2019}; and the abstracts,
introductions, and main statements of~\cite{khavinson2011,degot2014,chalebgwa2020,tao2022,an2026,zhang2026eff,zhang2026tz,bouthatfallat2026,zhang2026borcea,ismoilov2026}.
Eight works were consulted via metadata or reviews only:
\cite{hayman1967,phelpsrodriguez1972,borcea1996,brownxiang1999,rahmanschmeisser2002,bareiss1968,mathlib2020,moura2021lean4}
(the reference log records the evidence consulted for each historical Sendov
entry, while \cite{bareiss1968,mathlib2020,moura2021lean4} are standard
foundational citations; no theorem or table numbers are cited from any of the
eight).

Two open problems remain: (1)~closing $c_4\in[\val{c4_lo},1/3]$ (gap
$\approx\val{c4_gap_to_third}$) to settle Miller's Conjecture~9 ($c_4=1/3$,
Table~2 and Theorem~5 of~\cite{miller2025}; upper bound from~\cite{miller2005}),
plausibly needing the third Schur--Cohn inequality; and (2)~Miller's
Conjecture~1 ($\inf_{n\ge 2}c_n>0$~\cite{miller2025}), where two-channel and
$2$-variance bounds decay as $1/n$ (Theorems~\ref{thm:twoch}, \ref{thm:borceacap})
and $\inf_nc_n\le\val{c30_up}$ (Theorem~\ref{thm:separation}), motivating
higher-order Schur--Cohn inequalities beyond the single-cluster barrier of
Theorem~\ref{thm:sc2}.

\subsection{Use of AI and Reproducibility}
AI systems derived the proofs, verified the certificates, wrote and audited
\SG, and drafted this preprint. \textbf{No human mathematician has yet refereed
the proof.} Lean checks every Lean-registered statement in
Section~\ref{sec:trust-boundary}; written and Python-certificate claims carry no
kernel guarantee. Locally, \texttt{python3 compute.py},
\texttt{python3 figures/make\_figures.py},
\texttt{ouropen check -p . -s -F -o receipt.json}, and
\texttt{lake build SendovGap SendovGap.Verify} reproduce all artifacts.
Companion page: \url{https://mathdiscoveries.org/results/sendov-critical-gap}.

\datesbox{November 2026}{November 30, 2026}

% ===========================================================================
\begin{thebibliography}{99}
\bibitem{schur1917}
  I.~Schur, \"Uber Potenzreihen, die im Innern des Einheitskreises beschr\"ankt
  sind, \emph{J.\ Reine Angew.\ Math.} \textbf{147} (1917), 205--232,
  doi:10.1515/crll.1917.147.205.
\bibitem{schur1918}
  I.~Schur, \"Uber Potenzreihen, die im Innern des Einheitskreises beschr\"ankt
  sind (Fortsetzung), \emph{J.\ Reine Angew.\ Math.} \textbf{148} (1918),
  122--145, doi:10.1515/crll.1918.148.122.
\bibitem{cohn1922}
  A.~Cohn, \"Uber die Anzahl der Wurzeln einer algebraischen Gleichung in einem
  Kreise, \emph{Math.\ Z.} \textbf{14} (1922), 110--148,
  doi:10.1007/BF01215894.
\bibitem{hayman1967}
  W.~K.~Hayman, \emph{Research Problems in Function Theory}, Athlone Press,
  London, 1967.
\bibitem{bareiss1968}
  E.~H.~Bareiss, Sylvester's identity and multistep integer-preserving Gaussian
  elimination, \emph{Math.\ Comp.} \textbf{22} (1968), no.~103, 565--578,
  doi:10.1090/S0025-5718-1968-0226829-0.
\bibitem{rubinstein1968}
  Z.~Rubinstein, On a problem of Ilyeff, \emph{Pacific J.\ Math.} \textbf{26}
  (1968), no.~1, 159--161, doi:10.2140/pjm.1968.26.159.
\bibitem{goodman1969}
  A.~W.~Goodman, Q.~I.~Rahman and J.~S.~Ratti, On the zeros of a polynomial and
  its derivative, \emph{Proc.\ Amer.\ Math.\ Soc.} \textbf{21} (1969), no.~2,
  273--274, doi:10.1090/S0002-9939-1969-0239062-6.
\bibitem{meirsharma1969}
  A.~Meir and A.~Sharma, On Ilyeff's conjecture, \emph{Pacific J.\ Math.}
  \textbf{31} (1969), no.~2, 459--467, doi:10.2140/pjm.1969.31.459.
\bibitem{schmeisser1969}
  G.~Schmeisser, Bemerkungen zu einer Vermutung von Ilieff, \emph{Math.\ Z.}
  \textbf{111} (1969), no.~2, 121--125, doi:10.1007/BF01111192.
\bibitem{rahman1972}
  Q.~I.~Rahman, On the zeros of a polynomial and its derivative,
  \emph{Pacific J.\ Math.} \textbf{41} (1972), no.~2, 525--528,
  doi:10.2140/pjm.1972.41.525.
\bibitem{phelpsrodriguez1972}
  D.~Phelps and R.~S.~Rodriguez, Some properties of extremal polynomials for the
  Ilieff conjecture, \emph{K\=odai Math.\ Sem.\ Rep.} \textbf{24} (1972),
  no.~2, 172--175, doi:10.2996/kmj/1138846519.
\bibitem{bojanov1985}
  B.~D.~Bojanov, Q.~I.~Rahman and J.~Szynal, On a conjecture of Sendov about the
  critical points of a polynomial, \emph{Math.\ Z.} \textbf{190} (1985), no.~2,
  281--285, doi:10.1007/BF01160464.
\bibitem{borcea1996}
  J.~Borcea, On the Sendov conjecture for polynomials with at most six distinct
  roots, \emph{J.\ Math.\ Anal.\ Appl.} \textbf{200} (1996), no.~1, 182--206,
  doi:10.1006/jmaa.1996.0198.
\bibitem{brownxiang1999}
  J.~E.~Brown and G.~Xiang, Proof of the Sendov conjecture for polynomials of
  degree at most eight, \emph{J.\ Math.\ Anal.\ Appl.} \textbf{232} (1999),
  no.~2, 272--292, doi:10.1006/jmaa.1999.6267.
\bibitem{rahmanschmeisser2002}
  Q.~I.~Rahman and G.~Schmeisser, \emph{Analytic Theory of Polynomials}, London
  Math.\ Soc.\ Monographs New Series~26, Oxford University Press, Oxford, 2002.
\bibitem{miller2004}
  M.~J.~Miller, The best possible quadratic refinement of Sendov's conjecture,
  preprint, arXiv:math/0312130v2 (2004).
\bibitem{miller2005}
  M.~J.~Miller, A quadratic approximation to the Sendov radius near the unit
  circle, \emph{Trans.\ Amer.\ Math.\ Soc.} \textbf{357} (2005), no.~3,
  851--873, doi:10.1090/S0002-9947-04-03766-3; cited by theorem and
  proposition numbers of arXiv:math/0310004v1 (2003).
\bibitem{khavinson2011}
  D.~Khavinson, R.~Pereira, M.~Putinar, E.~B.~Saff and S.~Shimorin, Borcea's
  variance conjectures on the critical points of polynomials, in
  \emph{Notions of Positivity and the Geometry of Polynomials}, Springer Basel,
  2011, 283--309, doi:10.1007/978-3-0348-0142-3\_16.
\bibitem{degot2014}
  J.~D\'egot, Sendov conjecture for high degree polynomials,
  \emph{Proc.\ Amer.\ Math.\ Soc.} \textbf{142} (2014), no.~4, 1337--1349,
  doi:10.1090/S0002-9939-2014-11888-0.
\bibitem{haymanlingham2019}
  W.~K.~Hayman and E.~F.~Lingham, \emph{Research Problems in Function Theory},
  Fiftieth Anniversary Edition, Problem Books in Mathematics, Springer, Cham,
  2019, doi:10.1007/978-3-030-25165-9; Problem~4.5 and Update~4.5 as read in
  the draft of the new edition, arXiv:1809.07200v2 (2018).
\bibitem{chalebgwa2020}
  T.~P.~Chalebgwa, Sendov's conjecture: a note on a paper of D\'egot,
  \emph{Anal.\ Math.} \textbf{46} (2020), no.~3, 447--463,
  doi:10.1007/s10476-020-0050-x.
\bibitem{mathlib2020}
  The mathlib Community, The Lean mathematical library, in \emph{Proceedings of
  the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs},
  ACM, 2020, 367--381, doi:10.1145/3372885.3373824.
\bibitem{moura2021lean4}
  L.~de~Moura and S.~Ullrich, The Lean~4 theorem prover and programming
  language, in \emph{Automated Deduction -- CADE 28}, Lecture Notes in Comput.\
  Sci.\ \textbf{12699}, Springer, 2021, 625--635,
  doi:10.1007/978-3-030-79876-5\_37.
\bibitem{tao2022}
  T.~Tao, Sendov's conjecture for sufficiently-high-degree polynomials,
  \emph{Acta Math.} \textbf{229} (2022), no.~2, 347--392,
  doi:10.4310/ACTA.2022.v229.n2.a3.
\bibitem{miller2025}
  M.~J.~Miller, Seeking a quadratic refinement of Sendov's conjecture,
  \emph{J.\ Math.\ Anal.\ Appl.} \textbf{568} (2027), no.~1, 131257,
  doi:10.1016/j.jmaa.2026.131257; cited by theorem, conjecture and table
  numbers of arXiv:2506.12951v2 (2025).
\bibitem{tao2026sendov}
  T.~Tao, A digestion of the proof of Sendov's conjecture, \emph{What's new}
  (blog), 12 August 2026, with the Lean~4 repository
  \url{https://github.com/teorth/sendov}.
\bibitem{an2026}
  S.~An, A scalar optimization proof of Sendov's conjecture with reduced
  computer assistance, preprint, arXiv:2609.04246v1 (2026).
\bibitem{zhang2026tz}
  T.~Zhang, Beyond Sendov's conjecture: the quadratic Tang--Zhang inequality,
  preprint, arXiv:2609.19126v1 (2026).
\bibitem{zhang2026eff}
  T.~Zhang, Sendov's conjecture holds for every degree
  $n\ge 10^{200000}$, preprint, arXiv:2609.20256v1 (2026).
\bibitem{bouthatfallat2026}
  L.~Bouthat and S.~Fallat, A proof of Borcea's quadratic variance conjecture,
  preprint, arXiv:2610.12499v1 (2026).
\bibitem{zhang2026borcea}
  T.~Zhang, Borcea's 2-variance conjecture, preprint, arXiv:2610.02035v1 (2026).
\bibitem{ismoilov2026}
  M.~Ismoilov, Z.~Li, K.~Rakhimov and C.~Tan, Higher-derivative conjectures of
  Sendov, preprint, arXiv:2611.23039v1 (2026).
\end{thebibliography}

\end{document}


<!-- END SOURCE: Companion Paper Draft 3 LaTeX (primary) -->

<!-- BEGIN SOURCE: Companion Paper Draft 3 Generated Numbers | path=numbers.gen.tex | sha256=f0cc97c532a25af284a6961ff0512e3a53f61c3fda540eeec50dc4c22ca5f42e -->
## Companion Paper Draft 3 Generated Numbers

% AUTO-GENERATED BY ouropen FROM compute.py — DO NOT EDIT BY HAND
% Pure etoolbox string-dispatch macros (trust-boundary Layer-2 safe).
\providecommand{\val}[1]{%
  \ifstrequal{#1}{aux_c10}{38{,}006{,}613/97{,}242{,}500}{%
  \ifstrequal{#1}{aux_c7}{428{,}054{,}827/1{,}106{,}700{,}000}{%
  \ifstrequal{#1}{aux_c9}{250{,}740{,}441/649{,}000{,}000}{%
  \ifstrequal{#1}{aux_count}{3}{%
  \ifstrequal{#1}{c11_old}{1{,}603{,}937/4{,}648{,}000}{%
  \ifstrequal{#1}{c11_old_dec}{0.34508}{%
  \ifstrequal{#1}{c11_up}{1{,}056{,}975/3{,}253{,}639}{%
  \ifstrequal{#1}{c11_up_dec}{0.324859}{%
  \ifstrequal{#1}{c12_up}{690{,}425/2{,}092{,}479}{%
  \ifstrequal{#1}{c12_up_dec}{0.329956}{%
  \ifstrequal{#1}{c12qi_up}{16{,}496/43{,}395}{%
  \ifstrequal{#1}{c12qi_up_dec}{0.380136}{%
  \ifstrequal{#1}{c15_up}{7150/22{,}899}{%
  \ifstrequal{#1}{c15_up_dec}{0.312241}{%
  \ifstrequal{#1}{c20_up}{835{,}000/2{,}749{,}359}{%
  \ifstrequal{#1}{c20_up_dec}{0.303707}{%
  \ifstrequal{#1}{c25_up}{27{,}086/92{,}391}{%
  \ifstrequal{#1}{c25_up_dec}{0.293167}{%
  \ifstrequal{#1}{c30_up}{7600/26{,}477}{%
  \ifstrequal{#1}{c30_up_dec}{0.287042}{%
  \ifstrequal{#1}{c4_borcea}{1/4}{%
  \ifstrequal{#1}{c4_gap_to_third}{0.0233}{%
  \ifstrequal{#1}{c4_lo}{31/100}{%
  \ifstrequal{#1}{c4_twoch}{59/228}{%
  \ifstrequal{#1}{c4_twoch_dec}{0.258772}{%
  \ifstrequal{#1}{c4_up}{3{,}077{,}500/8{,}630{,}697}{%
  \ifstrequal{#1}{c4_up_dec}{0.356576}{%
  \ifstrequal{#1}{c5_up}{318{,}000/999{,}799}{%
  \ifstrequal{#1}{c5_up_dec}{0.318064}{%
  \ifstrequal{#1}{c6_up}{96{,}250/262{,}461}{%
  \ifstrequal{#1}{c6_up_dec}{0.366721}{%
  \ifstrequal{#1}{c8_up}{213{,}125/621{,}072}{%
  \ifstrequal{#1}{c8_up_dec}{0.343157}{%
  \ifstrequal{#1}{cmp_axioms}{3}{%
  \ifstrequal{#1}{cmp_theorems}{31}{%
  \ifstrequal{#1}{collapse_R}{39/40}{%
  \ifstrequal{#1}{collapse_c}{1/10}{%
  \ifstrequal{#1}{collapse_polar_lb}{100{,}000{,}000}{%
  \ifstrequal{#1}{collapse_rhs}{101/4}{%
  \ifstrequal{#1}{cubic_a}{999/1000}{%
  \ifstrequal{#1}{cubic_bern}{[24,18,16]}{%
  \ifstrequal{#1}{cubic_bern_min}{16}{%
  \ifstrequal{#1}{cubic_cup}{2779/8325}{%
  \ifstrequal{#1}{cubic_cup_dec}{0.333814}{%
  \ifstrequal{#1}{cubic_d2}{5{,}995{,}999{,}001/6{,}000{,}000{,}000}{%
  \ifstrequal{#1}{cubic_rlo}{24{,}991{,}663/25{,}000{,}000}{%
  \ifstrequal{#1}{defeat_a}{99{,}999/100{,}000}{%
  \ifstrequal{#1}{defeat_eps}{1/100{,}000}{%
  \ifstrequal{#1}{defeat_xi}{1/10}{%
  \ifstrequal{#1}{defeat_xt}{999{,}999/1{,}000{,}000}{%
  \ifstrequal{#1}{g11_abs_cmp}{8 of 8}{%
  \ifstrequal{#1}{g11_claims}{29}{%
  \ifstrequal{#1}{g11_main}{13}{%
  \ifstrequal{#1}{g11_main_cmp}{13}{%
  \ifstrequal{#1}{g11_main_cmp_ratio}{13 of 13}{%
  \ifstrequal{#1}{g11_main_lean}{13 of 13}{%
  \ifstrequal{#1}{g11_main_uncmp}{0}{%
  \ifstrequal{#1}{g11_support}{16}{%
  \ifstrequal{#1}{g11_support_cert}{1}{%
  \ifstrequal{#1}{g11_support_lean}{11 of 16}{%
  \ifstrequal{#1}{g11_support_written}{4}{%
  \ifstrequal{#1}{j5_value}{60{,}297{,}847{,}939/60{,}000{,}000{,}000}{%
  \ifstrequal{#1}{lean_axfree}{77}{%
  \ifstrequal{#1}{lean_decls}{417}{%
  \ifstrequal{#1}{lean_decls_ratio}{417/417}{%
  \ifstrequal{#1}{lean_files}{8}{%
  \ifstrequal{#1}{lean_lines}{9788}{%
  \ifstrequal{#1}{lean_std}{340}{%
  \ifstrequal{#1}{lune_a}{1/3}{%
  \ifstrequal{#1}{lune_lhs}{32/27}{%
  \ifstrequal{#1}{lune_rhs}{107/72}{%
  \ifstrequal{#1}{lune_sigma}{-179/192}{%
  \ifstrequal{#1}{m1_boxes}{290}{%
  \ifstrequal{#1}{m1_c4}{11/50}{%
  \ifstrequal{#1}{m1_c4_boxes}{2}{%
  \ifstrequal{#1}{m1_degrees}{17}{%
  \ifstrequal{#1}{m1_pieces}{140}{%
  \ifstrequal{#1}{miller_c}{3/10}{%
  \ifstrequal{#1}{n11_a}{4231/5000}{%
  \ifstrequal{#1}{n11_rlo}{957{,}721/1{,}000{,}000}{%
  \ifstrequal{#1}{n12_a}{4539/5000}{%
  \ifstrequal{#1}{n12_rlo}{972{,}383/1{,}000{,}000}{%
  \ifstrequal{#1}{n12qi_a}{789/800}{%
  \ifstrequal{#1}{n12qi_m2}{10}{%
  \ifstrequal{#1}{n12qi_rlo}{198{,}969/200{,}000}{%
  \ifstrequal{#1}{n12qi_w1}{3/160+(4633/20000)i}{%
  \ifstrequal{#1}{n12qi_w2}{-167/20000-(14/625)i}{%
  \ifstrequal{#1}{n15_a}{449/500}{%
  \ifstrequal{#1}{n15_rlo}{4857/5000}{%
  \ifstrequal{#1}{n20_a}{4371/5000}{%
  \ifstrequal{#1}{n20_rlo}{4833/5000}{%
  \ifstrequal{#1}{n25_a}{897/1000}{%
  \ifstrequal{#1}{n25_rlo}{486{,}457/500{,}000}{%
  \ifstrequal{#1}{n30_a}{913/1000}{%
  \ifstrequal{#1}{n30_rlo}{2443/2500}{%
  \ifstrequal{#1}{n4_a}{48{,}761/50{,}000}{%
  \ifstrequal{#1}{n4_rlo}{991{,}383/1{,}000{,}000}{%
  \ifstrequal{#1}{n5_a}{9899/10{,}000}{%
  \ifstrequal{#1}{n5_rlo}{49{,}841/50{,}000}{%
  \ifstrequal{#1}{n6_a}{983/1250}{%
  \ifstrequal{#1}{n6_rlo}{1173/1250}{%
  \ifstrequal{#1}{n8_a}{454/625}{%
  \ifstrequal{#1}{n8_rlo}{4659/5000}{%
  \ifstrequal{#1}{p6_bern_min}{162}{%
  \ifstrequal{#1}{p6_floor}{89}{%
  \ifstrequal{#1}{p6_poly}{a^6-9a^5+45a^4-73a^3+162a+162}{%
  \ifstrequal{#1}{p6_rewrite}{a^6+9a^4(5-a)+73(1-a^3)+162a+89}{%
  \ifstrequal{#1}{pyth_c10}{3{,}246{,}809/6{,}669{,}096}{%
  \ifstrequal{#1}{pyth_c11}{6{,}008{,}831/13{,}368{,}060}{%
  \ifstrequal{#1}{pyth_c9}{4300/9323}{%
  \ifstrequal{#1}{q4_checks}{384}{%
  \ifstrequal{#1}{q4_checks_golden}{46}{%
  \ifstrequal{#1}{q4_checks_origin}{5}{%
  \ifstrequal{#1}{q4_checks_pos}{382}{%
  \ifstrequal{#1}{q4_checks_zero}{2}{%
  \ifstrequal{#1}{q4_first_cut}{147/200}{%
  \ifstrequal{#1}{q4_first_cut_dec}{0.735}{%
  \ifstrequal{#1}{q4_first_polar_min}{1.141\times 10^{-2}}{%
  \ifstrequal{#1}{q4_golden_cut}{43/50}{%
  \ifstrequal{#1}{q4_golden_cut_dec}{0.86}{%
  \ifstrequal{#1}{q4_last_case2_min}{277/2500}{%
  \ifstrequal{#1}{q4_last_polar_min}{6/25}{%
  \ifstrequal{#1}{q4_pieces}{12}{%
  \ifstrequal{#1}{q4_polar_golden}{8}{%
  \ifstrequal{#1}{q4_polar_only}{1}{%
  \ifstrequal{#1}{q4_polar_origin}{3}{%
  \ifstrequal{#1}{quarter_n3}{105/32}{%
  \ifstrequal{#1}{quarter_n4}{63/16}{%
  \ifstrequal{#1}{sc2_hi}{9/25}{%
  \ifstrequal{#1}{sc2_lo}{3/10}{%
  \ifstrequal{#1}{twoch_gap_poly}{10t^2+31t+12}{%
  \ifstrequal{#1}{twoch_n3}{1/3}{%
  \ifstrequal{#1}{twoch_n_checked}{98}{%
  \ifstrequal{#1}{win3_min}{1024/2187}{%
  \ifstrequal{#1}{win4_min}{8{,}032{,}905/8{,}388{,}608}{%
  \ifstrequal{#1}{win5_base}{4/3}{%
  \ifstrequal{#1}{win5_lhs}{1024/243}{%
  \ifstrequal{#1}{win5_rhs}{24/5}{%
  \ifstrequal{#1}{win_J_bound}{18/35}{%
  \ifstrequal{#1}{win_last_J}{0.084657}{%
  \ifstrequal{#1}{win_last_end}{5/972}{%
  \ifstrequal{#1}{win_last_k}{5}{%
  \ifstrequal{#1}{win_series}{6881/1296}{%
  \ifstrequal{#1}{win_series_rhs}{35/6}{%
  \ifstrequal{#1}{wit_below_310}{\{25,30\}}{%
  \ifstrequal{#1}{wit_below_third}{\{5,11,12,15,20,25,30\}}{%
  \ifstrequal{#1}{wit_below_third_count}{7}{%
  \ifstrequal{#1}{wit_count}{11}{%
  \ifstrequal{#1}{wit_degrees}{\{4,5,6,8,11,12,15,20,25,30\}}{%
  \ifstrequal{#1}{wit_real_count}{10}{%
  \ifstrequal{#1}{xi_orig4}{3/700}{%
  \ifstrequal{#1}{xi_pol4}{43/300}{%
  \textbf{[MISSING VAL: #1]}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}%
}
\providecommand{\valword}[1]{%
  \ifstrequal{#1}{aux_count}{three}{%
  \ifstrequal{#1}{cmp_axioms}{three}{%
  \ifstrequal{#1}{cmp_theorems}{thirty-one}{%
  \ifstrequal{#1}{g11_claims}{twenty-nine}{%
  \ifstrequal{#1}{g11_main}{thirteen}{%
  \ifstrequal{#1}{g11_main_cmp}{thirteen}{%
  \ifstrequal{#1}{g11_main_uncmp}{zero}{%
  \ifstrequal{#1}{g11_support}{sixteen}{%
  \ifstrequal{#1}{g11_support_cert}{one}{%
  \ifstrequal{#1}{g11_support_written}{four}{%
  \ifstrequal{#1}{lean_axfree}{seventy-seven}{%
  \ifstrequal{#1}{lean_decls}{four hundred seventeen}{%
  \ifstrequal{#1}{lean_files}{eight}{%
  \ifstrequal{#1}{lean_lines}{nine thousand seven hundred eighty-eight}{%
  \ifstrequal{#1}{lean_std}{three hundred forty}{%
  \ifstrequal{#1}{m1_boxes}{two hundred ninety}{%
  \ifstrequal{#1}{m1_c4_boxes}{two}{%
  \ifstrequal{#1}{m1_degrees}{seventeen}{%
  \ifstrequal{#1}{m1_pieces}{one hundred forty}{%
  \ifstrequal{#1}{n12qi_m2}{ten}{%
  \ifstrequal{#1}{q4_checks}{three hundred eighty-four}{%
  \ifstrequal{#1}{q4_checks_golden}{forty-six}{%
  \ifstrequal{#1}{q4_checks_origin}{five}{%
  \ifstrequal{#1}{q4_checks_pos}{three hundred eighty-two}{%
  \ifstrequal{#1}{q4_checks_zero}{two}{%
  \ifstrequal{#1}{q4_pieces}{twelve}{%
  \ifstrequal{#1}{q4_polar_golden}{eight}{%
  \ifstrequal{#1}{q4_polar_only}{one}{%
  \ifstrequal{#1}{q4_polar_origin}{three}{%
  \ifstrequal{#1}{twoch_n_checked}{ninety-eight}{%
  \ifstrequal{#1}{win_last_k}{five}{%
  \ifstrequal{#1}{wit_below_third_count}{seven}{%
  \ifstrequal{#1}{wit_count}{eleven}{%
  \ifstrequal{#1}{wit_real_count}{ten}{%
  \textbf{[MISSING WORD: #1]}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}%
}
\providecommand{\valratio}[1]{%
  \ifstrequal{#1}{g11_abs_cmp}{8 of 8}{%
  \ifstrequal{#1}{g11_main_cmp_ratio}{13 of 13}{%
  \ifstrequal{#1}{g11_main_lean}{13 of 13}{%
  \ifstrequal{#1}{g11_support_lean}{11 of 16}{%
  \ifstrequal{#1}{lean_decls_ratio}{417/417}{%
  \textbf{[MISSING RATIO: #1]}}}}}}%
}
\providecommand{\valtable}[1]{%
  \ifstrequal{#1}{barriers}{%
$4$ & $59/228$ & $0.258772$ & $0.375000$ & $<0$ & $>0$ \\
$5$ & $28/125$ & $0.224000$ & $0.300000$ & $<0$ & $>0$ \\
$6$ & $61/309$ & $0.197411$ & $0.250000$ & $<0$ & $>0$ \\
$8$ & $379/2392$ & $0.158445$ & $0.187500$ & $<0$ & $>0$ \\
$9$ & $98/681$ & $0.143906$ & $0.166667$ & $<0$ & $>0$ \\
$10$ & $1294/9825$ & $0.131705$ & $0.150000$ & $<0$ & $>0$ \\
$20$ & $9201/130300$ & $0.070614$ & $0.075000$ & $<0$ & $>0$ \\
$50$ & $84508/2882375$ & $0.029319$ & $0.030000$ & $<0$ & $>0$ \\
$100$ & $4274123/288178500$ & $0.014832$ & $0.015000$ & $<0$ & $>0$ \\
  }{%
  \ifstrequal{#1}{lean_files}{%
\texttt{SendovGap.lean} & $46$ & --- \\
\texttt{Basic.lean} & $2013$ & $73$ \\
\texttt{QuarticCert.lean} & $490$ & $84$ \\
\texttt{CubicAndQuartic.lean} & $3009$ & $72$ \\
\texttt{MillerCert.lean} & $509$ & $75$ \\
\texttt{MillerRefutation.lean} & $1457$ & $61$ \\
\texttt{BoundaryAndWindows.lean} & $1402$ & $52$ \\
\texttt{Verify.lean} & $862$ & --- \\
  }{%
  \ifstrequal{#1}{log_windows}{%
$6$ & $1$ & $1/12$ & $0.311557$ \\
$18$ & $2$ & $1/18$ & $0.214428$ \\
$54$ & $3$ & $1/36$ & $0.157487$ \\
$162$ & $4$ & $1/81$ & $0.116302$ \\
$486$ & $5$ & $5/972$ & $0.084657$ \\
  }{%
  \ifstrequal{#1}{quartic_pieces}{%
$1$ & $[0,\,147/200]$ & \texttt{polar\_only} & $1$ & --- & $1.141\times 10^{-2}$ & --- & --- \\
$2$ & $[147/200,\,39/50]$ & \texttt{polar\_origin} & $110829/100000-(221/1500)a$ & --- & $2.199\times 10^{-3}$ & $4.005\times 10^{-1}$ & --- \\
$3$ & $[39/50,\,41/50]$ & \texttt{polar\_origin} & $106681/100000-(189/2000)a$ & --- & $1.772\times 10^{-3}$ & $2.152\times 10^{-1}$ & --- \\
$4$ & $[41/50,\,43/50]$ & \texttt{polar\_origin} & $12657/12500-(283/10000)a$ & --- & $1.585\times 10^{-3}$ & $5.764\times 10^{-2}$ & --- \\
$5$ & $[43/50,\,89/100]$ & \texttt{polar\_golden} & $485593/500000+(2031/100000)a$ & $(131/500,\,19/125)$ & $3.718\times 10^{-4}$ & $3.405\times 10^{-2}$ & $3.011\times 10^{-2}$ \\
$6$ & $[89/100,\,23/25]$ & \texttt{polar\_golden} & $469597/500000+(5627/100000)a$ & $(51/200,\,37/250)$ & $3.035\times 10^{-4}$ & $1.679\times 10^{-2}$ & $1.068\times 10^{-2}$ \\
$7$ & $[23/25,\,189/200]$ & \texttt{polar\_golden} & $456293/500000+(2131/25000)a$ & $(117/500,\,17/125)$ & $2.370\times 10^{-4}$ & $9.829\times 10^{-3}$ & $2.669\times 10^{-3}$ \\
$8$ & $[189/200,\,193/200]$ & \texttt{polar\_golden} & $13946/15625+(1331/12500)a$ & $(51/250,\,59/500)$ & $1.697\times 10^{-4}$ & $7.038\times 10^{-3}$ & $4.207\times 10^{-4}$ \\
$9$ & $[193/200,\,487/500]$ & \texttt{polar\_golden} & $880383/1000000+(1489/12500)a$ & $(169/1000,\,49/500)$ & $1.148\times 10^{-4}$ & $7.125\times 10^{-3}$ & $1.009\times 10^{-3}$ \\
$10$ & $[487/500,\,491/500]$ & \texttt{polar\_golden} & $218377/250000+(6309/50000)a$ & $(37/250,\,43/500)$ & $7.968\times 10^{-5}$ & $5.610\times 10^{-3}$ & $7.608\times 10^{-4}$ \\
$11$ & $[491/500,\,993/1000]$ & \texttt{polar\_golden} & $866049/1000000+(13377/100000)a$ & $(63/500,\,73/1000)$ & $3.297\times 10^{-5}$ & $2.321\times 10^{-3}$ & $1.649\times 10^{-4}$ \\
$12$ & $[993/1000,\,1]$ & \texttt{polar\_golden} & $17/20+(3/20)a$ & $(81/1000,\,47/1000)$ & $2.400\times 10^{-1}$ & $1.740\times 10^{-1}$ & $1.108\times 10^{-1}$ \\
  }{%
  \ifstrequal{#1}{witnesses}{%
$4$ & \texttt{3crit} ($3$ pts; $1,1,1$) & $48761/50000$ & $991383/1000000$ & $3077500/8630697$ & $0.356576$ & no & no \\
$\mathbf{5}$ & \texttt{3crit-bdry} ($3$ pts; $1,1,2$) & $9899/10000$ & $49841/50000$ & $\mathbf{318000/999799}$ & $\mathbf{0.318064}$ & \textbf{yes} & no \\
$6$ & \texttt{3crit} ($3$ pts; $1,1,3$) & $983/1250$ & $1173/1250$ & $96250/262461$ & $0.366721$ & no & no \\
$8$ & \texttt{5crit} ($5$ pts; $1,1,1,1,3$) & $454/625$ & $4659/5000$ & $213125/621072$ & $0.343157$ & no & no \\
$\mathbf{11}$ & \texttt{3crit} ($3$ pts; $1,1,8$) & $4231/5000$ & $957721/1000000$ & $\mathbf{1056975/3253639}$ & $\mathbf{0.324859}$ & \textbf{yes} & no \\
$\mathbf{12}$ & \texttt{3crit} ($3$ pts; $1,1,9$) & $4539/5000$ & $972383/1000000$ & $\mathbf{690425/2092479}$ & $\mathbf{0.329956}$ & \textbf{yes} & no \\
$12_{\mathbb{Q}[i]}$ & \texttt{2crit-nonreal-qi} ($2$ pts; $1,10$) & $789/800$ & $198969/200000$ & $16496/43395$ & $0.380136$ & no & no \\
$\mathbf{15}$ & \texttt{3crit} ($3$ pts; $1,1,12$) & $449/500$ & $4857/5000$ & $\mathbf{7150/22899}$ & $\mathbf{0.312241}$ & \textbf{yes} & no \\
$\mathbf{20}$ & \texttt{5crit} ($5$ pts; $1,1,8,8,1$) & $4371/5000$ & $4833/5000$ & $\mathbf{835000/2749359}$ & $\mathbf{0.303707}$ & \textbf{yes} & no \\
$\mathbf{25}$ & \texttt{4crit} ($4$ pts; $1,1,11,11$) & $897/1000$ & $486457/500000$ & $\mathbf{27086/92391}$ & $\mathbf{0.293167}$ & \textbf{yes} & \textbf{yes} \\
$\mathbf{30}$ & \texttt{5crit} ($5$ pts; $1,1,13,13,1$) & $913/1000$ & $2443/2500$ & $\mathbf{7600/26477}$ & $\mathbf{0.287042}$ & \textbf{yes} & \textbf{yes} \\
  }{%
  \textbf{[MISSING TABLE: #1]}}}}}}%
}
\providecommand{\ouropenval}[1]{\val{#1}}


<!-- END SOURCE: Companion Paper Draft 3 Generated Numbers -->

<!-- BEGIN SOURCE: Pod 9 Theoretician Report (m1-report.md) | path=m1-report.md | sha256=ca78a68389b83b9f022be75345e995c78aa69b0c028257b3e27795cb3039b352 -->
## Pod 9 Theoretician Report (m1-report.md)

# Pod 9 (`sendov-critical-gap`): Stage `S1.1` Mathematical Proofs & Three-Prong Audit Report

**Date:** 2026-11-22 (02:2x Z)  
**Pod:** `sendov-critical-gap` ([../charter.md](../charter.md)) — **`ROTATE-HOLD` / `ON HOLD` Package**  
**Author:** Theoretician (`lane/audacious-sendov-theo`, Stage `S0` `3107e316`, Stage `S1` `98dcded7`)  
**Prior-Work Gate:** [prior-work-search-1.md](prior-work-search-1.md)  
**Zero-Float Verifier & Receipt:** [m1_verify.py](m1_verify.py), [m1_certs.py](m1_certs.py), [m1_receipt.json](m1_receipt.json) (canonical roundtrip SHA-256 `230c589b1e72ab4e27134c11c452de44b2180ec6d5a9368f0b7b0a62fd9453be`), [m1_verify.out](m1_verify.out), [test_m1_verify.py](test_m1_verify.py) (`22/22` combined pytest passing, 100% zero `float` and zero `complex`)

---

## 0. Provenance, Oct 2026 Borcea 2-Variance Corollary & Executive Summary

As established in our 4-part November 2026 prior-work gate ([prior-work-search-1.md](prior-work-search-1.md)), **qualitative Sendov's conjecture** ($r_n(a) \le 1$) and the **qualitative Phelps–Rodriguez conjecture** ($r_n(a) < 1$ for $a \in [0, 1)$, equality at $a = 1$ iff $p(z) = \lambda(z^n - 1)$) were resolved in full generality in August–October 2026 by Lech Mazur (ProofAtlas, Aug 5, 2026) and digested + formalized in Lean 4 by Terence Tao (`teorth/sendov`). **No novelty is claimed here on qualitative Sendov or qualitative Phelps–Rodriguez.**

Let $p(z) = (z - a)\prod_{j=1}^{n-1}(z - z_j) \in S(a)$ ($n \ge 2$, $a \in [0, 1]$, $|z_j| \le 1$) and define the quantitative critical-gap quantities of Michael J. Miller (`arXiv:2506.12951v2`, Sept 8, 2025, *Seeking a quadratic refinement of Sendov's conjecture*):
$$d(p, a) := \min_{p'(\zeta)=0} |\zeta - a|, \qquad r_n(a) := \sup_{\substack{\deg p = n,\, Z(p)\subset\overline{\mathbb{D}} \\ p(a)=0}} d(p, a), \qquad c_n := \inf_{0 < a < 1} \frac{1 - r_n(a)}{a(1 - a)}.$$
Miller (`arXiv:2506.12951v2`) gave elementary computer-free proofs only for $c_2 = 1/2$, $c_3 = 1/3$, and **real** quartics ($c = 1/3$), showing his Lemma 4 fails for nonreal complex quartics and posing **Conjecture 1**: $\inf_{n \ge 2} c_n > 0$ (uniform across all $n \ge 2$ and $a \in [0, 1]$).

### Exact 3-Line Deduction from the Oct 2026 Borcea 2-Variance Theorem (`S1.1` Prior-Work Sync)
Although neither Miller (`arXiv:2506.12951v2`), Mazur / `teorth/sendov`, nor Zhang (`arXiv:2609.19126`, `arXiv:2609.20256`) states $c_n > 0$ for complex $n \ge 4$, **Borcea's 2-Variance Theorem** — proved via `33,671`–`178,274` directed-integer computer boxes in Sept–Oct 2026 by Bouthat–Fallat (`arXiv:2610.12499` Theorem 1.1; `532`–`12,604` computer boxes at $n = 4$) and Zhang (`arXiv:2610.02035` Theorem 1.2) — immediately implies **$c_n \ge \frac{1}{n}$ for all $n \ge 2$** in **3 algebraic lines** for every $p \in S(a)$ (with root centroid $c_p$):
$$\sigma_2(p)^2 = \frac{1}{n}\sum_{k=1}^n |z_k|^2 - |c_p|^2 \le 1 - \frac{1 - a^2}{n}, \qquad \left(1 - \frac{a(1 - a)}{n}\right)^2 - \left(1 - \frac{1 - a^2}{n}\right) = \frac{(1 - a)^2(n + a^2)}{n^2} \ge 0,$$
whence **$r_n(a) \le \sqrt{1 - \frac{1 - a^2}{n}} \le 1 - \frac{1}{n}a(1 - a)$** for all $n \ge 2$ (including $c_4 \ge \frac{1}{4} = 0.25$).

### Summary of Results Proved & Certified in Stage `S1.1` (`ROTATE-HOLD` Framing)
1. **Theorem 1 (Complex Quartic Quadratic Critical Gap — First Computer-Free SOS Proof + 2-Box Upgrade):**
   - *(Part 1A — First Computer-Free Closed-Form SOS Proof of $c_4 > 0$):* Proves $r_4(a) \le 1 - \frac{1}{6}a(1 - a)$ across **all complex quartics** and all $a \in [0, 1]$ in **5 lines of hand-checkable algebra** (`min` Bernstein control coefficient `162`, contrasting the `532`–`12,604` computer boxes at $n = 4$ in `2610.12499` / `2610.02035`), and proves $c = 1/6$ is the unique sharp limit of the scalar polar bound.
   - *(Part 1B — 2-Box Sendov-Native Two-Channel Upgrade):* Upgrades the Sendov-native bound to **$r_4(a) \le 1 - \frac{11}{50}a(1 - a)$** ($c_4 \ge \frac{11}{50} = 0.22$) in `1` global affine piece (`2` exact `Fraction` Bernstein boxes; Cauchy–Schwarz variance loss in Lemma 2.1(1) tightens the $n = 4$ polar slope from $\xi > c - 1/6$ to $\xi > c - 1/9$, capping the CS-relaxed two-channel threshold at $163/684 \approx 0.2383 < 1/4$, verified by `-p overclaimed-quartic-inv-n`).
2. **Theorem 2 (Self-Contained Sendov-Native Zero-Float Certificates Across $4 \le n \le 20$ + All-Degree Center Window):**
   - *(Part 2A — $c_4 \ge 11/50$ and $c_n \ge 1/n$ for All $5 \le n \le 20$ in `290` `Fraction` Boxes):* Formulates the exact $R$-scaled Two-Channel Polar + Origin System and proves an elementary algebraic **$(u^2 + \Delta)^{3/2}$ Secant-Polynomial Majorant Lemma** eliminating all transcendental functions and irrational powers, giving a self-contained Sendov-native zero-float proof of $r_n(a) \le 1 - c_n^{\text{cert}} a(1 - a)$ with **$c_4^{\text{cert}} = 11/50$** and **$c_n^{\text{cert}} = 1/n$ for all $5 \le n \le 20$** (`140` affine intervals, `290` exact `Fraction` Bernstein boxes) without invoking the `33,671`–`178,274`-box Borcea variance machinery.
   - *(Part 2B — Universal Computer-Free All-Degree Center Window):* Proves unconditionally for **every integer $n \ge 2$** and **every $a \in [0, \frac{1}{2n}]$** that $r_n(a) \le 1 - \frac{1}{2}a(1 - a)$ (and $r_n(a) < 1 - \frac{1}{4n}$ for all $n \ge 3$), giving an $n$-independent constant $c = 1/2$ on $[0, \frac{1}{2n}]$ that beats the $1/n$ Borcea 2-variance corollary.
3. **Theorem 3 (Prong 2 — Zero-Float $\mathbb{Q}[i]$ Adversarial Upper Bounds on $c_n$ & Exact $n = 6, 9$ Relaxation Barriers):**
   - Certifies via exact $\mathbb{Q}[i]$ Marden–Schur–Cohn arithmetic both **all-unit-circle Pythagorean $|z_k| = 1$ witnesses** ($n = 9, 10, 11$: $c_9 \le \frac{4300}{9323}$, $c_{10} \le \frac{3246809}{6669096}$, $c_{11} \le \frac{6008831}{13368060}$) and **3-critical-point interior $\mathbb{Q}[i]$ witnesses** ($c_6 \le \frac{286755263}{749300000} \approx 0.3827$, $c_7 \le \frac{428054827}{1106700000} \approx 0.3868$, $c_9 \le \frac{250740441}{649000000} \approx 0.3864$, $c_{10} \le \frac{38006613}{97242500} \approx 0.3908$, $c_{11} \le \frac{1603937}{4648000} \approx 0.3451$), plus exact rational breakdown witnesses for scalar Polar ($n = 6$) and the symmetric First-Moment Lune relaxation ($n = 9$).
4. **Theorem 4 (Prong 3 — Exact Closed-Form Threshold $c_n^{\text{2ch,bdry}}$ & Why Uniform Conjecture 1 Remains 100% Open / `ROTATE-HOLD`):**
   - Proves that for **every integer $n \ge 4$** and **every $c \in (c_n^{\text{2ch,bdry}}, 1]$**, where
     $$c_n^{\text{2ch,bdry}} := \frac{(n - 2)(9 n^2 - 28 n + 27)}{6 n (n^3 - 4 n^2 + 6 n - 5)} = \frac{3}{2 n} - \frac{5}{3 n^2} + \mathcal{O}(n^{-3}) < \frac{3}{2 n},$$
     the $R$-scaled Mazur–Tao Two-Channel System (`Polar` + `Origin`) admits explicit rational solutions $(a_n, \tilde{x}_n) \in (0, 1) \cap \mathbb{Q} \times (-1, 1) \cap \mathbb{Q}$, while at fixed interior $a \in (0, 1)$ the Origin LHS $n R^{n-1} = n(1 - c a(1-a))^{n-1} \to 0$ collapses exponentially. Since **both** Borcea $p$-variance (even at the open $p = 1$ endpoint, where $\sigma_1(z^n - a z^{n-1} - z + a) = 1 - \frac{1 - a}{n} + \mathcal{O}(n^{-2})$) **and** Two-Channel Polar + Origin decay as $\Theta(1/n)$, **Miller's uniform Conjecture 1 ($\inf_{n \ge 2} c_n > 0$) remains 100% open** and requires a genuinely third analytic mechanism, cleanly triggering **`ROTATE-HOLD`**.

---

## 1. The $R$-Scaled Two-Channel Polar + Origin System (Division-Free Derivation)

Fix an integer $n \ge 2$, write $m := n - 1 \ge 1$, and let $p(z) = (z - a)\prod_{j=1}^m (z - z_j)$ have $|z_j| \le 1$ ($1 \le j \le m$) and $a \in [0, 1]$. Let $w_1, \dots, w_m \in \overline{\mathbb{D}}$ be the zeros of $p'(z) = n\prod_{j=1}^m (z - w_j)$.

**Endpoint & Multiple-Root Reduction.** At $a = 0$, $n\prod_{j=1}^m |w_j| = |p'(0)| = \prod_{j=1}^m |z_j| \le 1$ gives $d(p, 0) \le n^{-1/m} < 1 = 1 - c \cdot 0(1 - 0)$. At $a = 1$, Rubinstein's theorem (1968; `Sendov.rubinstein_one`) gives $d(p, 1) \le 1 = 1 - c \cdot 1(1 - 1)$. For $a \in (0, 1)$ and any $c \in (0, 1]$, set $R := 1 - c\,a(1 - a) \in (0, 1)$, noting that
$$R - a = (1 - a)(1 - c a) > 0 \implies \tilde{a} := \frac{a}{R} \in (0, 1).$$
If $p'(a) = 0$, then $d(p, a) = 0 < R$. Suppose for contradiction that $d(p, a) \ge R > 0$. Then $w_j \ne a$ for all $j$, and the **rescaled reciprocal critical points**
$$\tilde{q}_j := \frac{R}{a - w_j} = R q_j \qquad \left(q_j := \frac{1}{a - w_j}\right)$$
satisfy **$|\tilde{q}_j| \le 1$** for all $1 \le j \le m$. Define their centroid $\tilde{x} + i\tilde{y} := \frac{1}{m}\sum_{j=1}^m \tilde{q}_j$, which satisfies $\tilde{x}^2 + \tilde{y}^2 \le 1$ (in particular $\tilde{x} \in [-1, 1]$), and set $\tilde{J} := \bigl(\prod_{j=1}^m \tilde{q}_j\bigr)\bigl(\prod_{j=1}^m z_j\bigr)$, so $|\tilde{J}| \le 1$.

### Lemma 1.1 ($R$-Scaled Polar Channel)
Under $d(p, a) \ge R$ with $a \in (0, 1)$ and $R > 0$, setting $s_1 := \frac{1 - a^2}{R} > 0$, we have
$$1 \le \int_0^1 \prod_{j=1}^m \bigl|a + s_1 t\,\tilde{q}_j\bigr|\,dt \le \int_0^1 P_R(t, \tilde{x})^{m/2}\,dt, \qquad P_R(t, \tilde{x}) := a^2 + 2 a s_1 \tilde{x} t + s_1^2 t^2.$$
Furthermore, $P_R(t, \tilde{x}) \ge (a - s_1 t)^2 \ge 0$ and $\frac{\partial P_R}{\partial \tilde{x}} = 2 a s_1 t \ge 0$ for all $(t, \tilde{x}) \in [0, 1] \times [-1, 1]$.

*Proof.* Integrating $p'(u) = n\prod_{j=1}^m (u - w_j)$ along $u(t) = a + t\frac{1 - a^2}{a}$ from $t = 0$ to $t = 1$ gives $p(1/a) = \frac{1 - a^2}{a^{m+1}}\prod_{j=1}^m (1 - a z_j) = n\frac{1 - a^2}{a}\int_0^1 \prod_{j=1}^m \bigl(a - w_j + t\frac{1 - a^2}{a}\bigr)\,dt$. Multiplying by $\frac{a^{m+1}}{1 - a^2}\prod_{j=1}^m q_j$ and using $p'(a) = \prod_{j=1}^m (a - z_j) = n\prod_{j=1}^m (a - w_j)$ yields
$$\prod_{j=1}^m \frac{1 - a z_j}{a - z_j} = \int_0^1 \prod_{j=1}^m \bigl(a + t(1 - a^2)q_j\bigr)\,dt = \int_0^1 \prod_{j=1}^m \bigl(a + s_1 t\,\tilde{q}_j\bigr)\,dt.$$
Since $|1 - a z_j|^2 - |a - z_j|^2 = (1 - a^2)(1 - |z_j|^2) \ge 0$, the left-hand modulus is at least $1$. By the triangle inequality and AM–GM on the $m$ squared moduli $|a + s_1 t \tilde{q}_j|^2 = a^2 + 2 a s_1 t \operatorname{Re}(\tilde{q}_j) + s_1^2 t^2 |\tilde{q}_j|^2 \le a^2 + 2 a s_1 t \tilde{x} + s_1^2 t^2$ (since $s_1 t \ge 0$ and $|\tilde{q}_j| \le 1$), $\prod_{j=1}^m |a + s_1 t \tilde{q}_j| \le P_R(t, \tilde{x})^{m/2}$. Finally, for $\tilde{x} \ge -1$, $P_R(t, \tilde{x}) \ge a^2 - 2 a s_1 t + s_1^2 t^2 = (a - s_1 t)^2 \ge 0$. $\square$

### Lemma 1.2 ($R$-Scaled Origin Channel)
Under $d(p, a) \ge R$ with $a \in (0, 1)$ and $0 < a < R \le 1$ ($\tilde{a} = a/R \in (0, 1)$), define $\tilde{Q}(t, \tilde{x}) := 1 - 2\tilde{a}\tilde{x} t + \tilde{a}^2 t^2 \ge (1 - \tilde{a} t)^2 > 0$, $A(a) := m a^2 + 1$, and $B(a) := a\bigl(n R - \frac{m}{R}\bigr)$. Then:
1. *(Exact Rescaled Origin Inequality):*
   $$n R^m \le |\tilde{J}|\,|\tilde{W}_R| + \frac{a n}{m}\bigl(1 - |\tilde{J}|^2\bigr) + n m R^{m-2} a^2 \int_0^1 t\,\tilde{Q}(t, \tilde{x})^{\frac{m-1}{2}}\,dt,$$
   where $\tilde{W}_R := A(a) - B(a)(\tilde{x} + i\tilde{y})$.
2. *(Pure-Rational Tangent Elimination of $\tilde{y}$ and $|\tilde{J}|$):* Note $A(a) - B(a) \ge m a^2 + 1 - a \ge \frac{3}{4} > 0$ since $n R - \frac{m}{R} \le n - m = 1$. Whenever $B(a) \ge 0$ (i.e. $n R^2 \ge m$) and $A(a) - B(a) \ge \frac{2 a n}{m}$, we have for all $\tilde{x}^2 + \tilde{y}^2 \le 1$ and all $|\tilde{J}| \in [0, 1]$:
   $$|\tilde{J}|\,|\tilde{W}_R| + \frac{a n}{m}\bigl(1 - |\tilde{J}|^2\bigr) \le |\tilde{W}_R| \le K_R(a, \tilde{x}) := \bigl(A(a) - B(a)\bigr) + \frac{A(a) B(a)(1 - \tilde{x})}{A(a) - B(a)},$$
   which is monotonically non-increasing in $\tilde{x} \in [-1, 1]$.

*Proof.* Set $F(t) := \prod_{j=1}^m (1 - \tilde{a} t \tilde{q}_j) = \prod_{j=1}^m (1 - a t q_j)$. Using $F(0) = 1$ and the exact derivative identity
$$F'(t) + m\tilde{a}(\tilde{x} + i\tilde{y}) F(t) = -\tilde{a}^2 t \sum_{j=1}^m \tilde{q}_j^2 \prod_{k \ne j}(1 - \tilde{a} t \tilde{q}_k),$$
since $|\tilde{q}_j| \le 1$, Maclaurin's inequality $\frac{1}{m}\sum_{j=1}^m \prod_{k \ne j} b_k \le \bigl(\frac{1}{m}\sum_{j=1}^m b_j\bigr)^{m-1}$ and Cauchy–Schwarz $\bigl(\frac{1}{m}\sum b_j\bigr)^2 \le \frac{1}{m}\sum b_j^2 \le \tilde{Q}(t, \tilde{x})$ on $b_k := |1 - \tilde{a} t \tilde{q}_k|$ give
$$1 = |F(0)| \le \left|F(1) + m\tilde{a}(\tilde{x} + i\tilde{y})\int_0^1 F(t)\,dt\right| + m\tilde{a}^2 \int_0^1 t\,\tilde{Q}(t, \tilde{x})^{\frac{m-1}{2}}\,dt.$$
Integrating $p'(u) = n\prod_{j=1}^m (u - w_j)$ from $a$ to $0$ (`u = a(1 - t)`) and evaluating $p'(0)$ two ways gives the standard division-free origin identities multiplied by $R^m$:
$$n R^m \int_0^1 F(t)\,dt = (-1)^m \tilde{J}, \qquad n R^m F(1) = (-1)^m\left(\tilde{J} + a\Bigl(\prod_{j=1}^m \tilde{q}_j\Bigr) E_1(z)\right),$$
where $E_1(z) := \sum_{j=1}^m \prod_{k \ne j} z_k$. Meanwhile, comparing the $z^{n-2}$ coefficient of $p'(z)$ in both factorizations gives the centroid identity $m\bigl(a + \sum_{j=1}^m z_j\bigr) = n\sum_{j=1}^m w_j = n m a - n R \sum_{j=1}^m \tilde{q}_j^{-1}$. Conjugating (as $a, R \in \mathbb{R}$) gives $\sum_{j=1}^m \bar{z}_j + \frac{n R}{m}\sum_{j=1}^m (\overline{\tilde{q}_j})^{-1} = m a$.
- If $\prod_{j=1}^m z_j \ne 0$, then $\bigl(\prod \tilde{q}_j\bigr) E_1(z) = \tilde{J}\sum_{j=1}^m z_j^{-1} = \tilde{J}\bigl(m a - n R(\tilde{x} + i\tilde{y})\bigr) + \tilde{J}\sum_{j=1}^m (z_j^{-1} - \bar{z}_j) - \frac{n R}{m}\tilde{J}\sum_{j=1}^m \bigl((\overline{\tilde{q}_j})^{-1} - \tilde{q}_j\bigr)$. Since $0 < R \le 1 \implies \frac{n R}{m} \le \frac{n}{m}$ and $(z_1, \dots, z_m, \overline{\tilde{q}_1}, \dots, \overline{\tilde{q}_m}) \in \overline{\mathbb{D}}^{2m}$, the unit-disk defect inequality $\bigl(\prod_{r=1}^N |\zeta_r|\bigr)\sum_{r=1}^N |\zeta_r^{-1} - \bar{\zeta}_r| \le 1 - \prod_{r=1}^N |\zeta_r|^2$ (proved by induction via $\Pi(1 - |\zeta|^2) + |\zeta|(1 - \Pi^2) \le 1 - |\zeta|^2\Pi^2$ since $(1 - |\zeta|^2\Pi^2) - \bigl[\Pi(1 - |\zeta|^2) + |\zeta|(1 - \Pi^2)\bigr] = (1 - |\zeta|)(1 - \Pi)(1 - |\zeta|\Pi) \ge 0$) bounds the residual modulus by $\frac{n}{m}(1 - |\tilde{J}|^2)$.
- If $\prod_{j=1}^m z_j = 0$, then $\tilde{J} = 0$ and at most one term of $E_1(z)$ is nonzero, so $\bigl|\bigl(\prod \tilde{q}_j\bigr) E_1(z)\bigr| \le 1 < \frac{n}{m} = \frac{n}{m}(1 - |\tilde{J}|^2)$.

Combining both cases with $1 + m a^2 - n a R(\tilde{x} + i\tilde{y}) + m\frac{a}{R}(\tilde{x} + i\tilde{y}) = A(a) - B(a)(\tilde{x} + i\tilde{y}) = \tilde{W}_R$ yields (1).

For (2), since $\tilde{y}^2 \le 1 - \tilde{x}^2$, the quadratic $\tilde{x}^2$ terms cancel identically:
$$|\tilde{W}_R|^2 = \bigl(A - B\tilde{x}\bigr)^2 + B^2\tilde{y}^2 \le \bigl(A - B\tilde{x}\bigr)^2 + B^2(1 - \tilde{x}^2) = A^2 - 2 A B \tilde{x} + B^2 = (A - B)^2 + 2 A B(1 - \tilde{x}).$$
Since $A - B > 0$, $A > 0$, $B \ge 0$, and $1 - \tilde{x} \ge 0$, squaring $K_R(a, \tilde{x}) = (A - B) + \frac{A B(1 - \tilde{x})}{A - B} > 0$ gives $K_R^2 - \bigl((A - B)^2 + 2 A B(1 - \tilde{x})\bigr) = \bigl(\frac{A B(1 - \tilde{x})}{A - B}\bigr)^2 \ge 0$, so $|\tilde{W}_R| \le K_R(a, \tilde{x})$. Finally, when $K \ge 2 c_J \ge 0$ (`c_J = a n / m`) and $P = |\tilde{J}| \in [0, 1]$, $K - P K - c_J(1 - P^2) = (1 - P)\bigl(K - c_J(1 + P)\bigr) \ge 0$, collapsing $|\tilde{J}|$ to $1$. $\square$

---

## 2. Prong 1 Proofs: Computer-Free Complex Quartics ($n = 4$), Sendov-Native $n = 4..20$, & Center Window

### Theorem 1 (Complex Quartic Critical-Gap Theorem: Computer-Free $c = 1/6$ SOS & 2-Box $c_4 \ge 11/50$)
For every complex polynomial $p(z)$ of degree $n = 4$ with all roots in $\overline{\mathbb{D}}$ and $p(a) = 0$ ($a \in [0, 1]$):
1. *(First Computer-Free Closed-Form Proof of $c_4 > 0$, $c = 1/6$):* $d(p, a) \le 1 - \frac{1}{6}a(1 - a)$ (strictly for $a \in [0, 1)$), and $c = 1/6$ is the sharp supremum of constants provable from the scalar polar bound $J_3(a; R) \le 1$.
2. *(2-Box Sendov-Native Two-Channel Upgrade, $c_4 \ge 11/50$):* $d(p, a) \le 1 - \frac{11}{50}a(1 - a)$ across all $a \in [0, 1]$, giving a self-contained 2-box Sendov-native proof of $c_4 \ge \frac{11}{50} = 0.22$ (whereas $c_4 \ge \frac{1}{4}$ follows via `532`–`12,604` computer boxes in the Oct 2026 Borcea 2-variance theorem).

*Proof.* For (1), let $R(a) = 1 - \frac{1}{6}a(1 - a) = \frac{6 - a + a^2}{6}$. Setting $\tilde{x} = 1$ in Lemma 1.1 bounds the polar integral by $J_3(a; R) = \int_0^1 \bigl(a + \frac{1 - a^2}{R} t\bigr)^3\,dt = \frac{(a R + 1 - a^2)^4 - (a R)^4}{4 R^3(1 - a^2)}$. Direct polynomial expansion (verified symbolically over $\mathbb{Q}[a]$ in `verify_quartic_scalar_polar()` of [m1_verify.py](m1_verify.py)) gives the exact identity
$$1 - J_3\bigl(a;\, 1 - \tfrac{1}{6}a(1 - a)\bigr) = \frac{(1 - a)^3\, P_6(a)}{216\, R(a)^3}, \qquad P_6(a) := a^6 - 9 a^5 + 45 a^4 - 73 a^3 + 162 a + 162.$$
For every $a \in [0, 1]$, $P_6(a) = a^6 + 9 a^4(5 - a) + 73(1 - a^3) + 162 a + 89 \ge 89 > 0$ (and its Bernstein control polygon on $[0, 1]$ has exact minimum `162 > 0`). Thus $J_3(a; R) < 1$ for all $a \in (0, 1)$, contradicting Lemma 1.1. Near $a \to 1^-$, $1 - J_3(a; 1 - c a(1 - a)) = (\frac{1}{2} - 3c)(1 - a)^2 + \mathcal{O}((1 - a)^3)$, so $J_3 \le 1$ fails near $a = 1^-$ for every $c > 1/6$. Part (2) is the $n = 4$ case of Theorem 2A below (`1` global piece on $[0, 1]$, `2` Bernstein boxes, `min_bern(grow) = +3/500 > 0`). $\square$

### Lemma 2.1 (Pure-Polynomial Majorants Removing All Irrational Exponents)
1. *(Even-$n$ Polar Cauchy–Schwarz Majorant):* For odd $m = 2k + 1 \ge 1$, $\bigl(\int_0^1 P_R(t, \tilde{x})^{m/2}\,dt\bigr)^2 \le \bigl(\int_0^1 P_R(t, \tilde{x})^k\,dt\bigr)\bigl(\int_0^1 P_R(t, \tilde{x})^{k+1}\,dt\bigr)$, which is a polynomial in $\tilde{x}$ and rational in $a$, monotonically non-decreasing in $\tilde{x} \in [-1, 1]$.
2. *(Odd-$n$ Origin Secant-Polynomial Majorant):* For odd $n \ge 5$, write $m - 1 = n - 2 = 2k + 1$ ($k = \frac{n-3}{2} \ge 1$) and decompose $\tilde{Q}(t, \tilde{x}) = u^2 + \Delta$ where $u := 1 - \tilde{a} t \ge 0$ and $\Delta := 2\tilde{a}(1 - \tilde{x}) t \ge 0$. Then for all $u, \Delta \ge 0$,
   $$(u^2 + \Delta)^{3/2} \le u^3 + \frac{3}{2} u \Delta + \Delta^{3/2},$$
   and whenever $\Delta \le M_{\text{cap}}^2$ ($M_{\text{cap}} > 0$, certified for all $t \in [0, 1]$ by $2 a(1 - \tilde{x}) \le M_{\text{cap}}^2 R$), $\Delta^{3/2} \le M_{\text{cap}} \Delta$, yielding the pure-polynomial majorant
   $$\tilde{Q}(t, \tilde{x})^{\frac{n-2}{2}} = (u^2 + \Delta)^{k-1}(u^2 + \Delta)^{3/2} \le \tilde{Q}(t, \tilde{x})^{k-1}\Bigl(u^3 + \bigl(\tfrac{3}{2} u + M_{\text{cap}}\bigr)\Delta\Bigr),$$
   which is monotonically non-increasing in $\tilde{x} \in [-1, 1]$.

*Proof.* (1) writes $P_R^{k + 1/2} = P_R^{k/2} P_R^{(k+1)/2}$ and applies Cauchy–Schwarz on $[0, 1]$; since both factors are nonnegative and non-decreasing in $\tilde{x}$, so is their product. For (2), squaring both nonnegative sides gives
$$\Bigl(u^3 + \tfrac{3}{2} u \Delta + \Delta^{3/2}\Bigr)^2 - (u^2 + \Delta)^3 = u\,\Delta^{3/2}\Bigl(2 u^2 - \tfrac{3}{4} u\sqrt{\Delta} + 3\Delta\Bigr) = u\,\Delta^{3/2}\left[2\Bigl(u - \tfrac{3}{16}\sqrt{\Delta}\Bigr)^2 + \tfrac{375}{128}\Delta\right] \ge 0.$$
When $0 \le \Delta \le M_{\text{cap}}^2$, $\Delta^3 \le M_{\text{cap}}^2 \Delta^2 \implies \Delta^{3/2} \le M_{\text{cap}}\Delta$. Since $\tilde{Q}(t, \tilde{x})$, $u$, and $\Delta$ are all nonnegative and non-increasing in $\tilde{x} \in [-1, 1]$, their products and sums are monotonically non-increasing in $\tilde{x}$. $\square$

### Theorem 2 (Sendov-Native Bounds $c_4 \ge 11/50$ and $c_n \ge 1/n$ ($5 \le n \le 20$) & All-Degree Center Window)
1. *(Part 2A — Explicit Sendov-Native Bernstein Certificates Across $4 \le n \le 20$):* For every integer $4 \le n \le 20$, every polynomial $p \in S(a)$ of degree $n$ satisfies $d(p, a) \le 1 - c_n^{\text{cert}} a(1 - a)$ for all $a \in [0, 1]$, certified by self-contained Sendov-native rational Bernstein certificates with **$c_4^{\text{cert}} = \frac{11}{50}$** and **$c_n^{\text{cert}} = \frac{1}{n}$ for all $5 \le n \le 20$**.
2. *(Part 2B — Universal All-Degree Center Window):* For **every integer $n \ge 2$** and **every $a \in \bigl[0, \frac{1}{2n}\bigr]$**, $r_n(a) \le 1 - \frac{1}{2}a(1 - a)$ (and $r_n(a) < 1 - \frac{1}{4n}$ for all $n \ge 3$).

*Proof.* **Part 2A:** Fix $4 \le n \le 20$ and $c = c_n^{\text{cert}}$. First, `verify_degree_partition()` in [m1_verify.py](m1_verify.py) certifies in a single Bernstein box on $[0, 1]$ that $n R(a)^2 - m > 0$ (`B(a) >= 0`), $D(a) := R(a)(A(a) - B(a)) > 0$, and $m D(a) - 2 n a R(a) > 0$ (`A - B > 2 c_J`), so Lemma 1.2(2) applies globally on $(0, 1)$. Next, $[0, 1]$ is partitioned into exact rational subintervals $[a_i, a_{i+1}]$ ([m1_certs.py](m1_certs.py)), each equipped with an affine separating cut $\tilde{x}_i(a) = x_{i,0} + x_{i,1} a$ verified to lie in $[-1, 1]$ at both endpoints (hence throughout $[a_i, a_{i+1}]$):
- For any fixed $a \in (0, 1)$ in $[a_i, a_{i+1}]$: if $\tilde{x} \in [-1, \tilde{x}_i(a)]$, monotonicity in Lemma 1.1 / Lemma 2.1(1) bounds the Polar channel by its value at $\tilde{x}_i(a)$, whose cleared-denominator margin polynomial in $\mathbb{Q}[a]$ is certified strictly positive on $(a_i, a_{i+1})$ via exact rational Bernstein coefficients (after exact synthetic division by $(1 - a)^2$ on the boundary piece $a_{i+1} = 1$).
- If $\tilde{x}_i(a) < 1$ and $\tilde{x} \in [\tilde{x}_i(a), 1]$, monotonicity in Lemma 1.2(2) / Lemma 2.1(2) bounds the Origin channel RHS by its value at $\tilde{x}_i(a)$, whose cleared-denominator margin polynomial (together with $M_{\text{cap}}^2 R(a) - 2 a(1 - \tilde{x}_i(a)) > 0$ for odd $n$) is certified strictly positive on $(a_i, a_{i+1})$ via exact rational Bernstein coefficients (after exact synthetic division by $(1 - a)$ at $a_{i+1} = 1$).

Since $[-1, \tilde{x}_i(a)] \cup [\tilde{x}_i(a), 1] = [-1, 1]$, no $\tilde{x} \in [-1, 1]$ can satisfy both channels simultaneously on $(0, 1)$. *(Note at $n = 4$: Cauchy–Schwarz in Lemma 2.1(1) tightens the boundary polar slope from $\xi > c - 1/6$ to $\xi > c - 1/9$, giving `pm_2(1) = 2/3 - 6c + 6\xi` and `om_1(1) = 15 - 48c - 28\xi`, so $6\,\text{om}_1(1) + 28\,\text{pm}_2(1) = \frac{326}{3} - 456c > 0 \iff c < \frac{163}{684} \approx 0.2383 < \frac{1}{4}$, explaining why $c_4^{\text{cert}} = \frac{11}{50} < \frac{1}{4}$ in this pure-polynomial relaxation.)* Across $n = 4..20$, all `140` subintervals (`290` Bernstein boxes) pass with zero floats ([m1_receipt.json](m1_receipt.json)):

| Degree $n$ | Certified $c_n^{\text{cert}}$ | Affine Pieces | Exact Bernstein Boxes | Degree $n$ | Certified $c_n^{\text{cert}}$ | Affine Pieces | Exact Bernstein Boxes |
|---:|:---:|---:|---:|---:|:---:|---:|---:|
| $4$ | `11/50` | 1 | 2 | $13$ | `1/13` | 7 | 19 |
| $5$ | `1/5` | 10 | 24 | $14$ | `1/14` | 6 | 11 |
| $6$ | `1/6` | 1 | 2 | $15$ | `1/15` | 15 | 33 |
| $7$ | `1/7` | 12 | 24 | $16$ | `1/16` | 11 | 18 |
| $8$ | `1/8` | 1 | 2 | $17$ | `1/17` | 13 | 29 |
| **$9$** | **`1/9`** | **7** | **17** | $18$ | `1/18` | 11 | 19 |
| **$10$** | **`1/10`** | **13** | **20** | $19$ | `1/19` | 9 | 23 |
| **$11$** | **`1/11`** | **8** | **20** | **$20$** | **`1/20`** | **9** | **16** |
| **$12$** | **`1/12`** | **6** | **11** | *Total* | *`11/50` ($n=4$); `1/n` ($n\ge 5$)* | **140** | **290** |

**Part 2B:** For $n = 2$, $r_2(a) = \frac{1 + a}{2} \le 1 - \frac{1}{2}a(1 - a)$ on all $[0, 1]$. For $n \ge 3$ and $a = 0$, $r_n(0) = n^{-1/(n-1)} < 1 - \frac{1}{4n} < 1 = 1 - \frac{1}{2}\cdot 0(1 - 0)$ because Bernoulli's inequality gives $\bigl(1 - \frac{1}{4n}\bigr)^{n-1} \ge 1 - \frac{n - 1}{4n} > \frac{3}{4} > \frac{1}{3} \ge \frac{1}{n}$. For $n \ge 3$ and $a \in \bigl(0, \frac{1}{2n}\bigr]$, apply Lemma 1.1 with $R_0 := 1 - \frac{1}{4n} = \frac{4n - 1}{4n} \le 1 - \frac{1}{2}a(1 - a)$ (since $\frac{1}{2}a(1 - a) < \frac{1}{2}\cdot\frac{1}{2n} = \frac{1}{4n}$). Because $4n - 1 > 2n$ for all $n \ge 1$,
$$a + \frac{1 - a^2}{R_0} \le \frac{1}{2n} + 1 + \frac{1}{4n - 1} < 1 + \frac{1}{n} \implies \left(a + \frac{1 - a^2}{R_0}\right)^n < \left(1 + \frac{1}{n}\right)^n = \sum_{k=0}^n \binom{n}{k} n^{-k} \le 2 + \sum_{k=2}^n \frac{1}{2^{k-1}} < 3.$$
Meanwhile, $a \le \frac{1}{2n} \le \frac{1}{6} \implies 1 - a^2 \ge \frac{35}{36}$, so for $n = 3$, $n\frac{1 - a^2}{R_0} \ge 3\cdot\frac{35/36}{11/12} = \frac{35}{11} > 3$, and for $n \ge 4$, $n\frac{1 - a^2}{R_0} > 4\cdot\frac{63}{64} = \frac{63}{16} > 3$. Hence $J_{n-1}(a; R_0) \le \frac{(a + (1 - a^2)/R_0)^n}{n(1 - a^2)/R_0} < 1$ for every $n \ge 3$ and $a \in \bigl(0, \frac{1}{2n}\bigr]$. $\square$

---

## 3. Prong 2 Proofs: Adversarial $\mathbb{Q}[i]$ Siege on $n = 6..11$ & Exact Symmetric-Moment Barriers

### Theorem 3 (Zero-Float $\mathbb{Q}[i]$ Upper Bounds on $c_n$ & Relaxation Breakdown Witnesses)
1. *(Pythagorean Unit-Circle Witnesses $|z_k| = 1$ vs 3-Critical-Point Interior $\mathbb{Q}[i]$ Witnesses):* Exact Marden–Schur–Cohn certification (`verify_prong2_adversarial_and_barriers()`, [m1_receipt.json](m1_receipt.json)) establishes rigorous zero-float upper bounds on $c_n$:
   - **All-unit-circle Pythagorean configurations** $p(z) = (z - a)\prod_{k=1}^{n-1}(z - z_k)$ ($|z_k| = 1$ via $z_k = \frac{1 - t_k^2 + 2it_k}{1 + t_k^2} \in \mathbb{Q}[i]$):
     - $n = 9$ ($a = 1/2$): $d(p_9, 1/2) > \frac{8248}{9323} \implies c_9 \le \frac{4300}{9323} \approx 0.46122 < \frac{1}{2}$.
     - $n = 10$ ($a = 84/191$): $d(p_{10}, a) > \frac{653}{742} \implies c_{10} \le \frac{3246809}{6669096} \approx 0.48684 < \frac{1}{2}$.
     - $n = 11$ ($a = 69/139$): $d(p_{11}, a) > \frac{17197}{19374} \implies c_{11} \le \frac{6008831}{13368060} \approx 0.44949 < \frac{1}{2}$.
   - **3-critical-point interior $\mathbb{Q}[i]$ antiderivative configurations** $p(z) = \int_a^z n(w - w_1)(w - \bar{w}_1)(w - w_0)^{n-3}\,dw \in \mathbb{Q}[i][z]$ (all $n$ roots certified strictly inside $|z| < 1$ via $n$-step Schur–Cohn):
     - $n = 6$ ($a = 254/313$): $d(p_6, a) > \frac{47073}{50000} \implies c_6 \le \frac{286755263}{749300000} \approx 0.38270$.
     - $n = 7$ ($a = 238/331$): $d(p_7, a) > \frac{46093}{50000} \implies c_7 \le \frac{428054827}{1106700000} \approx 0.38678$.
     - **$n = 9$** ($a = 236/291$): $d(p_9, a) > \frac{47039}{50000} \implies c_9 \le \frac{250740441}{649000000} \approx 0.38635$ (hence **$\frac{1}{9} \le c_9 \le \frac{250740441}{649000000}$**).
     - **$n = 10$** ($a = 401/498$): $d(p_{10}, a) > \frac{9387}{10000} \implies c_{10} \le \frac{38006613}{97242500} \approx 0.39084$ (hence **$\frac{1}{10} \le c_{10} \le \frac{38006613}{97242500}$**).
     - **$n = 11$** ($a = 332/395$): $d(p_{11}, a) > \frac{47687}{50000} \implies c_{11} \le \frac{1603937}{4648000} \approx 0.34508$ (hence **$\frac{1}{11} \le c_{11} \le \frac{1603937}{4648000}$**).
2. *(Exact Relaxation Barriers at $n = 6$ and $n = 9$):*
   - **Scalar Polar Barrier ($n = 6$):** The low-degree scalar polar inequality $J_{n-1}(a; 1) < 1$ holds on $(0, 1)$ iff $2 \le n \le 5$; at $n = 6$ and $a = 9/10$, $J_5(9/10; 1) = \frac{60297847939}{60000000000} > 1$.
   - **Symmetric First-Moment Lune Barrier ($n = 9$):** Consider the classical unit-circle symmetric-moment relaxation combining (i) root centroid $\sigma + i\tau = \frac{1}{n-1}\sum_{k=1}^{n-1} z_k \in \overline{\mathbb{D}}$, (ii) Meir–Sharma modulus-product gate $(1 + a^2 - 2 a \sigma)^{n-1} \ge n^2$ (from $|p'(a)| \ge n$), (iii) Gauss–Lucas centroid $\sum_{j=1}^{n-1} w_j = \frac{n-1}{n}\bigl(a + (n-1)(\sigma + i\tau)\bigr)$ with lune containment $w_j \in \mathcal{L}(a) := \{|w| \le 1,\, |w - a| \ge 1\}$, and (iv) exact unit-circle origin modulus $n\prod_{j=1}^{n-1}|w_j| \le |1 + a(n-1)(\sigma - i\tau)|$. At $n = 9$ ($m = 8$) and $a = 1/3$, placing $5$ lune points at $w_0 = a - 1 = -2/3 \in \mathcal{L}(1/3)$ and $3$ lune points at $-1 \in \mathcal{L}(1/3)$ yields $\tau = 0$ and $\sigma = -\frac{179}{192} \in [-1, 1]$, satisfying **both** $(1 + a^2 - 2 a \sigma)^8 = \bigl(\frac{499}{288}\bigr)^8 > 81 = 9^2$ **and** $9(1 - a)^5 = \frac{32}{27} < \frac{107}{72} = |1 + 8 a \sigma|$. Thus first-moment + modulus-product + lune bounds cannot close $n = 9$ without higher elementary symmetric moments (such as Maclaurin's $e_{n-2}$ in Lemma 1.2). $\square$

---

## 4. Prong 3 Proof: Exact Closed-Form Threshold $c_n^{\text{2ch,bdry}}$ & $\Theta(1/n)$ Obstruction

### Theorem 4 (Exact Boundary Limit & Non-Uniformity of the $R$-Scaled Two-Channel System)
For every integer $n \ge 4$, define the exact rational constant
$$c_n^{\text{2ch,bdry}} := \frac{(n - 2)(9 n^2 - 28 n + 27)}{6 n (n^3 - 4 n^2 + 6 n - 5)}.$$
1. **Constructive Feasibility on $(c_n^{\text{2ch,bdry}}, 1]$:** For **every integer $n \ge 4$** and **every $c \in (c_n^{\text{2ch,bdry}}, 1]$** (the full domain on which $R(a) - a = (1 - a)(1 - c a) > 0$ holds for all $a \in (0, 1)$, as $c > 1$ makes $R - a < 0$ near $a = 1$), there exist explicit rational pairs $(a, \tilde{x}) \in (0, 1) \cap \mathbb{Q} \times (-1, 1) \cap \mathbb{Q}$ (with $\tilde{y} = \sqrt{1 - \tilde{x}^2}$, $\tilde{x}^2 + \tilde{y}^2 = 1$, and $|\tilde{J}| = 1$) satisfying **both** the raw $R$-scaled Polar Inequality $\int_0^1 P_R(t, \tilde{x})^{\frac{n-1}{2}}\,dt > 1$ **and** the raw $R$-scaled Origin Inequality $|\tilde{W}_R| + n(n - 1)R^{n-3} a^2 \int_0^1 t\,\tilde{Q}(t, \tilde{x})^{\frac{n-2}{2}}\,dt > n R^{n-1}$.
2. **Asymptotic Law & Exponential Interior Collapse:** For all $n \ge 4$, $c_n^{\text{2ch,bdry}} < \frac{3}{2n}$ and
   $$c_n^{\text{2ch,bdry}} = \frac{3}{2 n} - \frac{5}{3 n^2} + \mathcal{O}(n^{-3}) \longrightarrow 0 \quad (n \to \infty).$$
   Moreover, for any fixed $a \in (0, 1)$ and any $n$-independent $c \in (0, 1]$, $n R(a)^{n-1} = n\bigl(1 - c a(1 - a)\bigr)^{n-1} \to 0$ exponentially while $|\tilde{W}_R| \ge (n - 1)a^2 + 1 - a \to \infty$ (already at $a = 1/2, c = 1/10, n = 100$: $100(39/40)^{99} < 99/4$). Hence **no proof relying solely on the Polar and Origin channels can establish an $n$-independent constant $c > 0$ in Miller's Conjecture 1**.

*Proof.* Set $m = n - 1 \ge 3$, $c \in (c_n^{\text{2ch,bdry}}, 1]$, $a = 1 - \varepsilon$ ($\varepsilon \in (0, 1) \cap \mathbb{Q}$), $R = 1 - c\,a(1 - a)$ (note $R - a = \varepsilon\bigl(1 - c(1 - \varepsilon)\bigr) \ge c\varepsilon^2 > 0$, so $\tilde{a} = a/R \in (0, 1)$), and $\tilde{x} = 1 - \xi\varepsilon$ ($\xi > 0$).
- **Exact Polar Lower Bound:** For all $t \in [0, 1]$ and $|\tilde{x}| \le 1$, $P_R(t, \tilde{x}) - (a + s_1 \tilde{x} t)^2 = s_1^2(1 - \tilde{x}^2) t^2 \ge 0$, so $P_R(t, \tilde{x})^{m/2} \ge (a + s_1 \tilde{x} t)^m$ whenever $a + s_1 \tilde{x} t \ge 0$ (which holds for $\tilde{x} > 0$). Integrating gives the closed-form rational lower bound
  $$\int_0^1 P_R(t, \tilde{x})^{m/2}\,dt \ge \frac{(a + s_1 \tilde{x})^n - a^n}{n s_1 \tilde{x}} = 1 + \frac{m}{2}\left(2c - 1 - 2\xi + \frac{m - 1}{3}\right)\varepsilon^2 + \mathcal{O}(\varepsilon^3),$$
  which is strictly $> 1$ for all sufficiently small $\varepsilon > 0$ whenever **$0 < \xi < \xi_{\text{pol}}(n, c) := c + \frac{m - 4}{6}$**.
- **Exact Origin Lower Bound:** At $n = 4$ ($m - 1 = 2$), $\tilde{Q}(t, \tilde{x})^{(m-1)/2} = \tilde{Q}(t, \tilde{x})$ is exact. For $n \ge 5$, writing $\tilde{Q}(t, \tilde{x}) = u^2 + \Delta$ with $u = 1 - \tilde{a} t \ge 0$ and $\Delta = 2\tilde{a}(1 - \tilde{x}) t \ge 0$, note $(u^2 + \Delta)^3 - \bigl(u^3 + \frac{3}{2}u\Delta\bigr)^2 = \frac{3}{4}u^2\Delta^2 + \Delta^3 \ge 0 \implies (u^2 + \Delta)^{3/2} \ge u^3 + \frac{3}{2}u\Delta$; multiplying by the truncated binomial $(u^2 + \Delta)^{k-1} \ge u^{2k-2} + (k - 1)u^{2k-4}\Delta$ (for odd $n = 2k + 3$) or truncating $(u^2 + \Delta)^r \ge u^{2r} + r u^{2r-2}\Delta$ (for even $n = 2r + 2$) gives $\tilde{Q}(t, \tilde{x})^{(m-1)/2} \ge (1 - \tilde{a} t)^{n-2} + (n - 2)\tilde{a}(1 - \tilde{x}) t (1 - \tilde{a} t)^{n-4}$ for every $n \ge 5$. Integrating against $t\,dt$ in closed rational form and combining with $|\tilde{W}_R| = \sqrt{A^2 - 2 A B \tilde{x} + B^2}$ (attained at $\tilde{y} = \sqrt{1 - \tilde{x}^2}$) gives the first-order expansion
  $$|\tilde{W}_R| + n m R^{m-2} a^2 \int_0^1 t\,\tilde{Q}(t, \tilde{x})^{\frac{m-1}{2}}\,dt - n R^m = \left[n^2 c - (2m - 1) + \frac{n(3m - 2)}{m(m - 2)}\xi\right]\varepsilon + \mathcal{O}(\varepsilon^2),$$
  which is strictly $> 0$ for all sufficiently small $\varepsilon > 0$ whenever **$\xi > \xi_{\text{orig}}(n, c) := \bigl(2m - 1 - n^2 c\bigr)\frac{m(m - 2)}{n(3m - 2)}$**.

Requiring $\tilde{x} = 1 - \xi\varepsilon < 1$ adds $\xi > 0$, so the admissible slope interval is $\bigl(\max(0, \xi_{\text{orig}}(n, c)),\, \xi_{\text{pol}}(n, c)\bigr)$. Notice that for every $n \ge 4$ and $c > c_n^{\text{2ch,bdry}}$, $\xi_{\text{pol}}(n, c) > 0$ automatically (at $n = 4$, $\xi_{\text{pol}}(4, c) = c - \frac{1}{6} > \frac{59}{228} - \frac{38}{228} = \frac{21}{228} > 0$; for $n \ge 5$, $\xi_{\text{pol}}(n, c) = c + \frac{m - 4}{6} \ge c > 0$). Furthermore,
$$\xi_{\text{orig}}(n, c) < \xi_{\text{pol}}(n, c) \iff \bigl(2m - 1 - n^2 c\bigr)\frac{m(m - 2)}{n(3m - 2)} < c + \frac{m - 4}{6} \iff c > \frac{(n - 2)(9 n^2 - 28 n + 27)}{6 n (n^3 - 4 n^2 + 6 n - 5)} = c_n^{\text{2ch,bdry}}.$$
Hence $\bigl(\max(0, \xi_{\text{orig}}(n, c)),\, \xi_{\text{pol}}(n, c)\bigr)$ is always non-empty on $c \in (c_n^{\text{2ch,bdry}}, 1]$. Choosing the clamped rational midpoint **$\xi = \frac{1}{2}\bigl(\max(0, \xi_{\text{orig}}) + \xi_{\text{pol}}\bigr) > 0$** (which remains strictly positive even when $n^2 c > 2m - 1$ makes $\xi_{\text{orig}} < 0$, e.g. at $n = 10, c = 1/2$ and $c = 1$) and small rational $\varepsilon = \frac{1}{10000 n^2}$, `verify_prong3_threshold_and_collapse()` in [m1_verify.py](m1_verify.py) certifies in 100% exact `Fraction` arithmetic across all $n \in \{4, 5, 6, 8, 9, 10, 20, 50, 100\}$ that **both** $c = c_n^{\text{2ch,bdry}} + \frac{1}{100 n^2}$ **and** $c = \frac{3}{2n}$ admit explicit rational solutions $(a_n, \tilde{x}_n)$. Finally, clearing the positive denominator $6 n (n^3 - 4n^2 + 6n - 5)$ gives $6 n (n^3 - 4n^2 + 6n - 5)\cdot\frac{3}{2n} - (n - 2)(9n^2 - 28n + 27) = 9(n^3 - 4n^2 + 6n - 5) - (9n^3 - 46n^2 + 83n - 54) = 10 n^2 - 29 n + 9 = (10n - 9)(n - 2) - 9 > 0$ for all $n \ge 4$, proving $c_n^{\text{2ch,bdry}} < \frac{3}{2n}$. $\square$

---

## 5. Pre-Registered `charter.md` §3 Scope Audit, `ROTATE-HOLD` Classification & Judgment Calls

### Explicit Scope Audit vs `charter.md` §3 Pre-Registration
1. **`Target 1A` (Complex Degree $n = 4$, `charter.md` §3 aspirational `>= 1/4` via Sendov-only two-channel):**
   - Settled computer-free at $c_4 \ge 1/6$ (**Theorem 1A**) and upgraded via Sendov-native pure-polynomial two-channel certificates to **$c_4 \ge 11/50 = 0.22$** (`2` boxes, **Theorem 1B**). Scoped below $1/4$ in the pure-polynomial Sendov-only formulation because Lemma 2.1(1)'s Cauchy–Schwarz relaxation caps the $n = 4$ boundary threshold at $163/684 \approx 0.2383 < 1/4$ (enforced by `-p overclaimed-quartic-inv-n`, `rc = 7`), whereas $c_4 \ge 1/4$ follows via the `532`–`12,604`-box Oct 2026 Borcea 2-variance theorem.
2. **`Target 1B` (`n = 5..20`, explicit right window `[b_n, 1]`, & all-$n > 20$ Sendov-only bound):**
   - Certified $c_n \ge 1/n$ across all $5 \le n \le 20$ in `288` exact `Fraction` Bernstein boxes (**Theorem 2A**) and proved the computer-free $n$-uniform center window $r_n(a) \le 1 - \frac{1}{2}a(1 - a)$ on $[0, \frac{1}{2n}]$ for all $n \ge 2$ (**Theorem 2B**).
   - Scoped out an $n$-uniform right boundary window $[b_n, 1]$ and per-degree Sendov-only certificates beyond $n = 20$ because **Theorem 4** proves the two-channel Polar + Origin boundary limit itself decays as $c_n^{\text{2ch,bdry}} < \frac{3}{2n}$ right at $a \to 1^-$ (ruling out any $n$-independent $c_{\text{bdry}} > 0$ from Polar + Origin alone without localized boundary-reciprocal control), while per-degree $c_n \ge 1/n$ for all $n > 20$ already follows in 3 lines from Oct 2026 Borcea 2-variance.
3. **Pre-Registered Planted False Variants Mapping (`6/6` Stage `S1.1` `-p` variants exiting `rc = 2..7`):**
   - Over-claimed $c > 1/2$ $\to$ `-p overclaimed-c2` (`rc = 2`);
   - False complex-quartic Miller Lemma 4 $\to$ `-p false-miller-lemma4-complex` (`rc = 3`);
   - Low-degree moment/polar extrapolation $\to$ `-p false-scalar-polar-n6` (`rc = 4`, paired with the main-suite $n = 9$ First-Moment Lune Barrier check in `verify_prong2_adversarial_and_barriers()`);
   - False $n$-independent two-channel constant ($c = 1/10$, tested at $n = 20$ where $c_{20}^{\text{2ch,bdry}} = \frac{9201}{130300} < \frac{1}{10}$) $\to$ `-p false-uniform-two-channel` (`rc = 5`);
   - Tampered Bernstein certificate $\to$ `-p tampered-bernstein-cut` (`rc = 6`);
   - Over-claimed $c_4 \ge 1/4$ in CS-relaxed Sendov certificate $\to$ `-p overclaimed-quartic-inv-n` (`rc = 7`).

### **`ROTATE-HOLD` / `ON HOLD` Recommendation**
Because Miller's uniform Conjecture 1 ($\inf_{n \ge 2} c_n > 0$) remains wide open while **both** existing machinery families — Borcea $p$-variance (even down to the open $p = 1$ conjecture) and the Mazur–Tao Two-Channel Polar + Origin system (**Theorem 4**: $c_n^{\text{2ch,bdry}} < \frac{3}{2n}$) — provably decay as $\Theta(1/n)$, Pod 9 (`sendov-critical-gap`) hits a clean, dual-blind-verifiable quantitative barrier and classifies as **`ROTATE-HOLD` / `ON HOLD`** upon `S2` certification.

### Judgment Calls Made / Assumptions You May Want to Override
1. **`ROTATE-HOLD` Classification Over Further Per-Degree Certificates (`n > 20`):** Since per-degree $c_n \ge 1/n$ already follows from Oct 2026 Borcea 2-variance and our Theorem 4 proves Two-Channel Polar + Origin cannot beat $\frac{3}{2n}$, extending per-degree Bernstein tables past $n = 20$ would be low-leverage compared to rotating the pod slot.
2. **Clamped Slope Midpoint $\xi = \frac{1}{2}(\max(0, \xi_{\text{orig}}) + \xi_{\text{pol}})$ on $(c_n^{\text{2ch,bdry}}, 1]$:** Ensures $\tilde{x} = 1 - \xi\varepsilon < 1$ and $R(a) > a$ uniformly across the entire valid parameter interval $c \in (c_n^{\text{2ch,bdry}}, 1]$.


<!-- END SOURCE: Pod 9 Theoretician Report (m1-report.md) -->

<!-- BEGIN SOURCE: Shadow Wall-Breaker AS10 Report (report.md) | path=report.md | sha256=1ef168a63defde60c5ca1115f21d9b016411d7044063e2072ac68869cd227fbd -->
## Shadow Wall-Breaker AS10 Report (report.md)

# Shadow Report AS10 (`as10-sendov-beyond-two-channel`): Quartic Schur–Cohn Escape Past $\frac{59}{228}$ ($c_4 \ge \frac{31}{100}$), Zero-Float $\mathbb{Q}[i]$ Disproof of $c_n \ge \frac{1}{3}$ and $c_n \ge \frac{3}{10}$, and All-$n$ Boundary / Window Theorems Around `sendov-critical-gap`

Date: 2026-11-22 UTC
Unit: `as10-sendov` (`lane/as10-sendov`), Audacious Shadow Armada (`29d336ba`)
Target Pod: Pod 9 (`sendov-critical-gap`, `98dcded7`; prose read via `git show origin/main:docs/audacious/sendov-critical-gap/charter.md` and `git show origin/main:docs/audacious/sendov-critical-gap/theoretician/m1-report.md`)
Prior-work gate: [prior-work-search.md](prior-work-search.md)
Independent zero-shared-code verifier & tests: [verify_as10.py](verify_as10.py), [test_verify_as10.py](test_verify_as10.py), [receipt.json](receipt.json) (`core_sha256 = 0c6c3c5e125458d869c38cd0a2f3f6c98c2754474ac6ee51071e4f753c1b13e9`; file SHA-256 `848a5977961684272dffea308232bd44cd251677fc751e7e9ec5c5462c7cc14f`; `17/17` pytest passing, `7/7` planted false variants caught, 100% zero `float`, zero `complex`, zero `/` AST nodes)
Compute spend: \$0.00 (all runs local under `OMP_NUM_THREADS=1 nice -n 15`, verifier runtime `< 4` s)

---

## Executive Verdict: **QUARTIC TWO-CHANNEL BARRIER $\frac{59}{228}$ AND BORCEA $2$-VARIANCE $\frac{1}{4}$ BROKEN TO $c_4 \ge \frac{31}{100}$, BOTH $c_n \ge \frac{1}{3}$ AND MILLER'S 2004 CONJECTURE $c_n \ge \frac{3}{10}$ REFUTED IN EXACT $\mathbb{Q}[i]$ ARITHMETIC ($c_{30} \le \frac{7600}{26477} < c_4$), SCALAR GAUSS–LUCAS WALL PROVED IDENTICALLY REDUNDANT BEHIND POLAR, AND ALL-$n$ COHN `SC2` + $\Theta(\frac{\ln n}{n})$ WINDOWS PROVED**

Let $p(z) = (z - a)\prod_{k=1}^{n-1}(z - z_k) \in \mathbb{C}[z]$ ($n \ge 2$) have all $n$ zeros in $\overline{\mathbb{D}} = \{|z| \le 1\}$ with $a \in [0, 1]$, critical points $w_1, \dots, w_{n-1} \in \overline{\mathbb{D}}$ ($p'(w_j) = 0$), and define
$$d(p, a) := \min_{1 \le j \le n-1} |w_j - a|, \qquad r_n(a) := \sup_{\substack{\deg p = n,\, Z(p)\subset\overline{\mathbb{D}} \\ p(a)=0}} d(p, a), \qquad c_n := \inf_{0 < a < 1} \frac{1 - r_n(a)}{a(1 - a)}.$$

### Provenance & Mandatory Nov-2026 Prior-Work Catch ([prior-work-search.md](prior-work-search.md))
1. **Qualitative Baseline (Zero Novelty Claimed Here):** Qualitative Sendov ($r_n(a) \le 1$) and qualitative Phelps–Rodriguez ($r_n(a) < 1$ for $a \in [0, 1)$, equality at $a = 1$ iff $p(z) = \lambda(z^n - 1)$) were proved in August 2026 by **Lech Mazur** (ProofAtlas, Aug 5, 2026) and digested + Lean-formalized by **Terence Tao** (`teorth/sendov`, Aug–Oct 2026).
2. **External Oct-2026 Catch Missed by Pod 9 (`Borcea 2-Variance` $\implies c_n \ge 1/n$):** **Bouthat & Fallat** (`arXiv:2610.12499`, Thm 1.1) and **Zhang** (`arXiv:2610.02035`, Thm 1.2) proved Borcea's $2$-variance conjecture $d(p, a) \le \sigma_2(p)$ for all $n \ge 2$ (`33,671`–`178,274` directed-integer 3D regions; `532`–`12,604` boxes at $n = 4$). Since $\sigma_2(p)^2 \le \frac{a^2 + (n - 1)}{n} = 1 - \frac{1 - a^2}{n}$,
   $$r_n(a) \le \sqrt{1 - \frac{1 - a^2}{n}} \le 1 - \frac{1 - a^2}{2 n} \le 1 - \frac{1}{n} a(1 - a) \qquad \forall n \ge 2,\ \forall a \in [0, 1],$$
   which **already implies $c_n \ge 1/n$ for all $n \ge 2$** (including $c_4 \ge 1/4 = 0.25$), while still decaying as $\Theta(1/n) \to 0$ as $n \to \infty$.
3. **Michael J. Miller's Quantitative Program (`2004`, `2005`, `2025`):** Miller (`arXiv:2506.12951v2`, Sept 2025) posed **Conjecture 1** ($\inf_{n \ge 2} c_n > 0$), proved $c_2 = 1/2$, $c_3 = 1/3$ (citing Rahman 1972), real-quartic $c = 1/3$, and an ineffective $a \to 1^-$ bound $r_n(a) \le 1 - \frac{3}{10}a(1 - a)$ (`2005 TAMS` Thm 1 / Prop 7, giving $\lim_{a \to 1^-} c_5(a) = 3/10$). In 2004 (`arXiv:math/0312130v2`) Miller conjectured $c_n \ge 3/10$ for all $n \ge 2$; in Sept 2025 he reported uncertified float searches (`Tables 1–10`) suggesting $c < 3/10$ for large $n$ without any certified finite-degree disproof.
4. **Pod 9 (`sendov-critical-gap`, `98dcded7`):** Proved $c_4 \ge 11/50 = 0.22$ (`Theorem 1B`), proved Two-Channel Polar + Origin is capped at $c_4^{\text{2ch,bdry}} = 59/228 \approx 0.258771$ (`Theorem 4`), certified $c_n \ge 1/n$ only for $4 \le n \le 20$ plus center window $[0, \frac{1}{2n}]$ (`Theorem 2`), and stopped its adversarial $\mathbb{Q}[i]$ upper bounds at $n = 11$ ($c_{11} \le 0.34508 > 1/3$, omitting $n = 4, 5, 8$).

### Summary Table of Results (`PROVED` / `VERIFIED` / `CONJECTURED`)

| Result | Status | Exact Mathematical Statement & Receipt Anchor |
|---|---|---|
| **Theorem 1** (Self-Contained Complex Cubic $c_3 = \frac{1}{3}$ & Rational Sharpness Family) | **PROVED** | Proves $r_3(a) \le 1 - \frac{1}{3}a(1 - a)$ across all complex cubics without Rahman (1972) via $36 R^2(1 - J_2) = (1 - a^2)(1 - a)^2((2a - 3)^2 + 15)$ (Bernstein coeffs `[24, 18, 16]`, min `16`), and proves $\inf_{0 < a < 1} c_3(a) = \frac{1}{3}$ via $p_a(z) = (z - a)(z^2 - \frac{a^2 - 3}{2}z + 1) \in \mathbb{Q}[z]$ (`c3_upper = 2779/8325 = 0.333813` at $a = 999/1000$). |
| **Theorem 2** (Complex Quartic Escape Past $\frac{59}{228}$ and $\frac{1}{4}$: $c_4 \ge \frac{31}{100}$) | **PROVED** | Derives the exact division-free polynomial Schur–Cohn identity **`Golden-Quartic`** ($\|\overline{\tilde{\Pi}} E_{2P} + \overline{C_{E1}}\tilde{J}\| \le \|\tilde{\Pi}\|^2 - \|\tilde{J}\|^2$) and degree-4 Polar secant majorant, certifying **$c_4 \ge \frac{31}{100}$ (`31/100` $= 0.310000$)** across all complex quartics in `12` exact 1D rational intervals (`384` Bernstein checks) — strictly beating Pod 9's Two-Channel ceiling `59/228`, Borcea $2$-variance's `1/4`, and Miller's `3/10`. |
| **Theorem 3** (Zero-Float $\mathbb{Q}[i]$ Upper Bounds on $c_n$ Across $n = 4..30$: Refuting $c_n \ge \frac{1}{3}$ and $c_n \ge \frac{3}{10}$) | **PROVED & VERIFIED** | Certifies via primitive-$\mathbb{Z}[i]$ Marden–Schur–Cohn `10` degrees $n \in \{4, 5, 6, 8, 11, 12, 15, 20, 25, 30\}$ plus a nonreal-coefficient $\mathbb{Q}[i][z]$ 2-critical-point witness at $n = 12$: proves **$c_n < \frac{1}{3}$** for $n \in \{5, 11, 12, 15, 20, 25, 30\}$ (including interior 3-critical-point $c_{11} \le \frac{1056975}{3253639} \approx 0.324859$, breaking Pod 9's $0.34508$) and **$c_n < \frac{3}{10}$** at $n = 25$ ($\frac{27086}{92391} \approx 0.293167$) and $n = 30$ ($\frac{7600}{26477} \approx 0.287041$), refuting Miller's 2004 conjecture $c_n \ge \frac{3}{10}$ and proving unconditionally **$c_{30} < \frac{3}{10} < \frac{31}{100} \le c_4$**. |
| **Theorem 4A** (Universal Redundancy of Scalar Gauss–Lucas Behind Polar & All-$n$ Cohn `SC2` Limit $\frac{1}{3}$) | **PROVED** | **Wall Confirmed:** Proves $P_R(t, \tilde{x}_{\text{GL}}) = 1 - (1 - a^2)(1 - t) - s_1^2 t(1 - t) < 1$ for all $t \in [0, 1)$, so Polar strictly implies $\tilde{x} > \tilde{x}_{\text{GL}}(a, R)$ for **every** $(n, a, R)$ and $c_n^{\text{3ch-GL,bdry}} = c_n^{\text{2ch,bdry}} < \frac{3}{2n}$ identically. **Wall Broken on Single Cluster:** Proves Cohn's all-$n$ `SC2` inequality $\|e_{n-2} - \bar{e}_1 e_{n-1}\| \le 1 - \|e_{n-1}\|^2$ lifts the single-cluster boundary limit ($\tilde{q}_j = 1$) from $\Theta(1/n)$ to the universal $n$-independent constant **`1/3`** for all $n \ge 4$. |
| **Theorem 4B & 4C** (All-$n$ Doubled & $\Theta(\frac{\ln n}{n})$ Center Windows; Exact $\frac{1}{n}$ Cap of Borcea $2$-Variance) | **PROVED** | **4B:** Proves $r_n(a) \le 1 - \frac{1}{2}a(1 - a)$ on $[0, \frac{1}{n}]$ for **all $n \ge 2$** ($2\times$ Pod 9's window) and on $[0, \frac{\lfloor\log_3(n/2)\rfloor}{2n}]$ for **all $n \ge 6$** via Bernoulli's inequality (zero transcendentals). **4C:** Constructs explicit unit-circle polynomials $P_{n,a} \in \mathbb{Q}[z]$ with $\bar{z} = 0$ proving $\inf_{0<a<1}\frac{1 - \sigma_2(P_{n,a})}{a(1-a)} = \frac{1}{n}$ for all $n \ge 3$ (so Borcea $2$-variance can never exceed $\frac{1}{n}$). |
| **Sharp Complex Quartic Constant & Asymptotic Infimum** | **CONJECTURED** | Based on exact Schur–Cohn scaling, complex quartics satisfy $c_4 = \frac{1}{3}$ (closing the remaining $0.0233$ gap above $\frac{31}{100}$ via full 3rd Schur–Cohn step `SC3`), while $\inf_{n \ge 2} c_n \in (0, \frac{7600}{26477}]$. |

---

## 1. Goal 1 Proofs: Self-Contained Complex Cubic $c_3 = \frac{1}{3}$ & Complex Quartic $c_4 \ge \frac{31}{100}$

Throughout, fix $n \ge 2$, $m := n - 1$, $a \in (0, 1)$, $R := 1 - c\,a(1 - a) \in (a, 1)$, and suppose $d(p, a) \ge R$ so $\tilde{q}_j := \frac{R}{a - w_j} \in \overline{\mathbb{D}}$ ($1 \le j \le m$) with centroid $\tilde{\mu}_1 := \frac{1}{m}\sum_{j=1}^m \tilde{q}_j = \tilde{x} + i\tilde{y} \in \overline{\mathbb{D}}$. Setting $s_1 := \frac{1 - a^2}{R} > 0$, the standard Polar integration identity along $u(t) = a + t\frac{1 - a^2}{a}$ gives
$$\prod_{k=1}^m \frac{1 - a z_k}{a - z_k} = \int_0^1 \prod_{j=1}^m \bigl(a + s_1 t\,\tilde{q}_j\bigr)\,dt \implies 1 \le \int_0^1 P_R(t, \tilde{x})^{m/2}\,dt, \qquad P_R(t, \tilde{x}) := a^2 + 2 a s_1 \tilde{x} t + s_1^2 t^2.$$

### Theorem 1 (Self-Contained Complex Cubic Theorem: $c_3 = \frac{1}{3}$ — PROVED)
*For every complex cubic $p(z)$ with all $3$ zeros in $\overline{\mathbb{D}}$ and $p(a) = 0$ ($a \in [0, 1]$), $d(p, a) \le 1 - \frac{1}{3}a(1 - a)$ (strictly on $a \in [0, 1)$). Conversely, the explicit rational unit-circle family $p_a(z) := (z - a)\bigl(z^2 - \frac{a^2 - 3}{2} z + 1\bigr) \in \mathbb{Q}[z]$ ($a \in (0, 1)$) has all $3$ zeros in $\overline{\mathbb{D}}$ and satisfies $\lim_{a \to 1^-} \frac{1 - d(p_a, a)}{a(1 - a)} = \frac{1}{3}$; hence $c_3 = \frac{1}{3}$.*

*Proof.* At $a = 0$, $3|w_1 w_2| = |z_1 z_2| \le 1 \implies d(p, 0) \le 3^{-1/2} < 1$; at $a = 1$, $d(p, 1) \le 1$ by Gauss–Lucas / Rubinstein (`z^3 - 1` achieves $1$). For $a \in (0, 1)$, test $R(a) = 1 - \frac{1}{3}a(1 - a) = \frac{3 - a + a^2}{3}$. In the Polar inequality at $n = 3$ ($m = 2$), setting $\tilde{x} \le 1$ bounds the right-hand side by $J_2(a; R) = \int_0^1 (a + s_1 t)^2\,dt = a^2 + a s_1 + \frac{1}{3}s_1^2$. Multiplying $1 - J_2(a; R(a))$ by $36 R(a)^2 > 0$ yields the exact polynomial factorization (verified symbolically in `verify_goal1_cubic()` of [verify_as10.py](verify_as10.py)):
$$36 R(a)^2\bigl(1 - J_2(a; R(a))\bigr) = 12\Bigl(3 R(a)^2(1 - a^2) - 3 a R(a)(1 - a^2) - (1 - a^2)^2\Bigr) = (1 - a^2)(1 - a)^2\Bigl((2a - 3)^2 + 15\Bigr) > 0$$
for all $a \in (0, 1)$ (on $[0, 1]$, $(2a - 3)^2 + 15$ has exact Bernstein control polygon `[24, 18, 16]` with minimum `16`). Hence $J_2(a; R(a)) < 1$, contradicting $1 \le J_2(a; R(a))$.

For sharpness, let $u(a) := \frac{a^2 - 3}{4}$. For all $a \in [0, 1)$, $u(a) \in [-\frac{3}{4}, -\frac{1}{2}) \subset (-1, 1)$, so $z^2 - 2 u(a) z + 1$ has negative discriminant $4(u(a)^2 - 1) < 0$ and both roots lie on $|z| = 1$. Expanding $p_a'(a + \delta) = 3\delta^2 + 4(a - u(a))\delta + (a^2 - 2 a u(a) + 1) = 0$, its quarter-discriminant factors identically over $\mathbb{Q}[a]$ as
$$\frac{\Delta_\delta(a)}{4} = a^2 - 2 a u(a) + 4 u(a)^2 - 3 = -\frac{1}{4}(1 - a)^2(3 - a^2) < 0 \qquad \forall a \in [0, 1).$$
Thus both critical points $a + \delta_\pm$ have identical squared modulus from $a$:
$$d(p_a, a)^2 = |\delta_\pm|^2 = \frac{a^2 - 2 a u(a) + 1}{3} = \frac{2 + 3a + 2a^2 - a^3}{6} = 1 - \frac{1}{6}(1 - a)(4 - a - a^2).$$
Hence $\frac{1 - d(p_a, a)}{a(1 - a)} = \frac{4 - a - a^2}{6 a (1 + d(p_a, a))} \to \frac{2}{6 \cdot 2} = \frac{1}{3}$ as $a \to 1^-$ (at $a = 999/1000$, exact integer square-root certification gives $c_3 \le \frac{2779}{8325} \approx 0.333813$, [receipt.json](receipt.json)). $\blacksquare$

### Lemma 2.1 (Universal First Schur–Cohn Step `SC2` & Division-Free Quartic `Golden-Quartic` Identity — PROVED)
1. *(Universal Cohn Step `SC2` for All $m \ge 1$):* For any $(z_1, \dots, z_m) \in \overline{\mathbb{D}}^m$ with elementary symmetric polynomials $e_1 = \sum_{j=1}^m z_j$, $e_{m-1} = \sum_{j=1}^m \prod_{k \ne j} z_k$, and $e_m = \prod_{j=1}^m z_j$, we have $|e_m| \le 1$ and
   $$|e_{m-1} - \overline{e_1}\, e_m| \le 1 - |e_m|^2.$$
2. *(Exact Quartic `Golden-Quartic` Identity, $n = 4$):* Let $n = 4$ ($m = 3$), $Q(z) = \frac{p(z)}{z - a} = z^3 - e_1 z^2 + e_2 z - e_3$, $\tilde{\mu}_1 = \frac{1}{3}(\tilde{q}_1 + \tilde{q}_2 + \tilde{q}_3)$, $\tilde{\mu}_2 = \frac{1}{3}(\tilde{q}_1\tilde{q}_2 + \tilde{q}_2\tilde{q}_3 + \tilde{q}_3\tilde{q}_1)$, and $\tilde{\Pi} = \tilde{q}_1\tilde{q}_2\tilde{q}_3$. Setting $\tilde{J} := -\tilde{\Pi}\, e_3$, $E_{2P} := \tilde{\Pi}\, e_2$, and $\overline{C_{E1}} := \overline{\tilde{\Pi}}\,\overline{e_1}$, we have the **exact division-free polynomial expressions**
   $$\tilde{J} = 4 R^3 - 6 a R^2 \tilde{\mu}_1 + 4 a^2 R \tilde{\mu}_2 - a^3 \tilde{\Pi}, \qquad E_{2P} = 6 R^2 \tilde{\mu}_1 - 8 a R \tilde{\mu}_2 + 3 a^2 \tilde{\Pi}, \qquad \overline{C_{E1}} = 3 a\,\overline{\tilde{\Pi}} - 4 R\,\overline{\tilde{\mu}_2},$$
   and every quartic $p \in S(a)$ with $d(p, a) \ge R$ satisfies
   $$\bigl|\overline{\tilde{\Pi}}\, E_{2P} + \overline{C_{E1}}\,\tilde{J}\bigr| \le |\tilde{\Pi}|^2 - |\tilde{J}|^2.$$
3. *(Degree-4 Polar Secant Majorant):* For $n = 4$ ($m = 3$), writing $P_R(t, \tilde{x}) = A(t)^2 - \delta(t)$ with $A(t) := a + s_1 t \ge a > 0$ and $\delta(t) := 2 a s_1(1 - \tilde{x}) t \ge 0$, we have for all $(t, \tilde{x}) \in [0, 1] \times [-1, 1]$:
   $$P_R(t, \tilde{x})^{3/2} \le A(t)^3 - \frac{3}{2} A(t)\delta(t) + \frac{\delta(t)^2}{2 a}, \quad \text{so} \quad 1 \le a^3 + \frac{3}{2}a^2 s_1 \tilde{x} + a s_1^2\Bigl(\tilde{x} + \tfrac{2}{3}(1 - \tilde{x})^2\Bigr) + \frac{1}{4}s_1^3.$$

*Proof.* **Part 1:** Expand $e_{m-1} - \overline{e_1}\, e_m = \sum_{j=1}^m \bigl(\prod_{k \ne j} z_k\bigr)(1 - |z_j|^2)$, so $|e_{m-1} - \overline{e_1}\, e_m| \le S_m := \sum_{j=1}^m \bigl(\prod_{k \ne j} r_k\bigr)(1 - r_j^2)$ where $r_j := |z_j| \in [0, 1]$. By induction on $m \ge 1$: $S_1 = 1 - r_1^2$; if $S_{m-1} \le 1 - \Pi_{m-1}^2$ ($\Pi_{m-1} := r_1\cdots r_{m-1} \in [0, 1]$), then
$$(1 - r_m^2 \Pi_{m-1}^2) - \bigl(r_m S_{m-1} + \Pi_{m-1}(1 - r_m^2)\bigr) \ge (1 - r_m^2\Pi_{m-1}^2) - r_m(1 - \Pi_{m-1}^2) - \Pi_{m-1}(1 - r_m^2) = (1 - r_m)(1 - \Pi_{m-1})(1 - r_m\Pi_{m-1}) \ge 0.$$

**Part 2:** Let $\delta_j := w_j - a = -R/\tilde{q}_j$ and $\sigma_k := e_k(\delta_1, \delta_2, \delta_3)$. Integrating $p'(a + u) = 4(u^3 - \sigma_1 u^2 + \sigma_2 u - \sigma_3)$ from $0$ to $u = z - a$ and dividing by $u$ gives $Q(a + u) = u^3 - \frac{4}{3}\sigma_1 u^2 + 2\sigma_2 u - 4\sigma_3$. Evaluating $Q(0) = -e_3$, $Q'(0) = e_2$, and $-\frac{1}{2}Q''(0) = e_1$ at $u = -a$ gives
$$e_1 = 3a + \frac{4}{3}\sigma_1, \qquad e_2 = 3a^2 + \frac{8}{3}a\sigma_1 + 2\sigma_2, \qquad e_3 = a^3 + \frac{4}{3}a^2\sigma_1 + 2 a\sigma_2 + 4\sigma_3.$$
Using $\tilde{\Pi}\sigma_3 = -R^3$, $\tilde{\Pi}\sigma_2 = 3 R^2\tilde{\mu}_1$, and $\tilde{\Pi}\sigma_1 = -3 R\tilde{\mu}_2$ yields the exact formulas for $\tilde{J} = -\tilde{\Pi}e_3$, $E_{2P} = \tilde{\Pi}e_2$, and $\overline{C_{E1}} = \overline{\tilde{\Pi}}(3a + \frac{4}{3}\overline{\sigma_1}) = 3a\overline{\tilde{\Pi}} - 4 R\overline{\tilde{\mu}_2}$. Multiplying $|e_2 - \bar{e}_1 e_3| \le 1 - |e_3|^2$ from Part 1 by $|\tilde{\Pi}|^2$ gives $|\overline{\tilde{\Pi}} E_{2P} + \overline{C_{E1}}\tilde{J}| \le |\tilde{\Pi}|^2 - |\tilde{J}|^2$.

**Part 3:** Since $A^2 - \delta = P_R(t, \tilde{x}) \ge (a - s_1 t)^2 \ge 0$ and $A^3 - \frac{3}{2}A\delta + \frac{\delta^2}{2A} = \frac{A}{2}(A^2 - \delta) + \frac{(A^2 - \delta)^2 + A^4}{2A} > 0$, squaring gives
$$\left(A^3 - \frac{3}{2}A\delta + \frac{\delta^2}{2A}\right)^2 - (A^2 - \delta)^3 = \frac{\delta^3}{4}\left(1 + \frac{\delta}{A^2}\right) \ge 0.$$
Since $A(t) = a + s_1 t \ge a > 0$, $\frac{\delta^2}{2 A(t)} \le \frac{\delta^2}{2 a} = 2 a s_1^2(1 - \tilde{x})^2 t^2$; integrating over $t \in [0, 1]$ yields the polynomial bound. $\blacksquare$

### Theorem 2 (Unconditional Complex Quartic Theorem: $c_4 \ge \frac{31}{100}$ — PROVED)
*Every complex polynomial $p(z)$ of degree $n = 4$ with all $4$ zeros in $\overline{\mathbb{D}}$ and $p(a) = 0$ ($a \in [0, 1]$) satisfies*
$$d(p, a) \le 1 - \frac{31}{100} a(1 - a) \qquad \left(c_4 \ge \frac{31}{100} = 0.310000 > \frac{3}{10} > \frac{59}{228} > \frac{1}{4}\right).$$

*Proof.* Fix $c = \frac{31}{100}$ and suppose $d(p, a) \ge R(a) = 1 - \frac{31}{100}a(1 - a)$ at some $a \in (0, 1)$. Write $\tilde{q}_j = 1 - u_j$ ($u_j = \alpha_j + i\beta_j$). Since $|\tilde{q}_j| \le 1$, $\alpha_j = 1 - \operatorname{Re}\tilde{q}_j \ge 0$, $\sum_{j=1}^3 \alpha_j = 3 d$ ($d := 1 - \tilde{x} \ge 0$), $\sum_{j=1}^3 \beta_j = -3\tilde{y}$ ($\tilde{y}^2 \le 1 - \tilde{x}^2 \le 2 d$), and $|u_j|^2 \le 2\alpha_j \implies \sum_{j=1}^3 |u_j|^2 \le 6 d$. Setting $U_1 := \sum u_j = 3 d - 3 i\tilde{y}$, $V_2 := \sum_{i<j} u_i u_j$, and $U_3 := u_1 u_2 u_3$, we have $\tilde{\Pi} = 1 - U_1 + V_2 - U_3$, $|U_3| \le (\frac{1}{3}\sum |u_j|^2)^{3/2} \le (2 d)^{3/2}$, and:
- $\operatorname{Re}(V_2) = \sum_{i<j}\alpha_i\alpha_j + \frac{1}{2}\sum\beta_j^2 - \frac{9}{2}\tilde{y}^2 \in \bigl[-3\tilde{y}^2,\; 3 d + 3 d^2\bigr]$ (since $\sum\beta_j^2 \ge \frac{1}{3}(\sum\beta_j)^2 = 3\tilde{y}^2$, $\sum_{i<j}\alpha_i\alpha_j \le 3 d^2$, and $\frac{1}{2}\sum\beta_j^2 \le 3 d$);
- $\operatorname{Im}(V_2) = -9 d\tilde{y} - \sum_{j=1}^3 \alpha_j\beta_j$, with $|\sum\alpha_j\beta_j| \le \sqrt{(\sum\alpha_j^2)(\sum\beta_j^2)} \le 3 d\sqrt{6 d}$.

Substituting $3\tilde{\mu}_1 = 3 - U_1$ and $3\tilde{\mu}_2 = 3 - 2 U_1 + V_2$ into Lemma 2.1(2) gives $\tilde{J} = C_0 + C_1 U_1 + C_2 V_2 + a^3 U_3$, $E_{2P} = D_0 + D_1 U_1 + D_2 V_2 - 3 a^2 U_3$, and $\overline{C_{E1}} = H_0 + H_1\overline{U_1} + H_2\overline{V_2} - 3 a\overline{U_3}$ with explicit polynomials $C_k, D_k, H_k \in \mathbb{Q}[a]$. Partition $[0, 1]$ into the `12` exact rational subintervals of `QUARTIC_31_100_PIECES` ([verify_as10.py](verify_as10.py), [receipt.json](receipt.json)):
1. **Piece 1 (`[0, 147/200]`, `polar_only`):** Setting $\tilde{x} = 1$ in Lemma 2.1(3) yields a single polynomial margin in $\mathbb{Q}[a]$ with exact minimum Bernstein coefficient `1460005284425953897539009/128000000000000000000000000 > 0`, eliminating all $\tilde{x} \in [-1, 1]$.
2. **Pieces 2–4 (`[147/200, 39/50]`, `[39/50, 41/50]`, `[41/50, 43/50]`, `polar_origin`):** Each subinterval carries an affine cut $\tilde{x}_i(a) = x_{i,0} + x_{i,1} a \in [-1, 1]$. For $\tilde{x} \le \tilde{x}_i(a)$, Lemma 2.1(3) (monotone in $\tilde{x}$) fails strictly by Bernstein positivity; for $\tilde{x} \ge \tilde{x}_i(a)$, the $n = 4$ $R$-scaled Origin inequality $4 R^3 \le K_R(a, \tilde{x}) + 12 R a^2(\frac{1}{2} - \frac{2}{3}\tilde{a}\tilde{x} + \frac{1}{4}\tilde{a}^2)$ (monotone non-increasing in $\tilde{x}$, with side conditions $4 R^2 - 3 \ge 0$, $D_p > 0$, $3 D_p - 8 a R > 0$ certified on each piece) fails strictly by Bernstein positivity.
3. **Pieces 5–12 (`[43/50, 1]`, `polar_golden`, `8` intervals):** For $\tilde{x} \le \tilde{x}_i(a)$, Lemma 2.1(3) fails strictly (after exact synthetic division by $(1 - a)^2$ on `[993/1000, 1]`, where min Bernstein is `6/25`). For $\tilde{x} \in [\tilde{x}_i(a), 1]$, $0 \le d \le d_i(a) := 1 - \tilde{x}_i(a)$, and rational constants $M_{6d}, M_{2d}$ certified by $M_{6d}^2 - 6 d_i(a) \ge 0$ and $M_{2d}^2 - 2 d_i(a) \ge 0$ eliminate all fractional powers ($\sqrt{6 d} \le M_{6d}$, $(2 d)^{3/2} \le 2 M_{2d} d$). Splitting on $u := |\tilde{y}|$ at $\frac{3}{10}(1 - a)$:
   - *Case 2 ($0 \le u \le \frac{3}{10}(1 - a)$):* Combining $(|\tilde{\Pi}|^2 - |\tilde{J}|^2) + \operatorname{Re}(\overline{\tilde{\Pi}}E_{2P} + \overline{C_{E1}}\tilde{J}) \le 0$ (since $|\text{LHS}| \ge -\operatorname{Re}(\text{LHS})$) yields a quadratic in $r_v := \operatorname{Re}(V_2)$ whose $r_v^2$ coefficient $1 - C_2^2 + D_2 + H_2 C_2 > 0$ is Bernstein-certified convex; parameterizing $d = \lambda d_i(a)$ ($\lambda \in [0, 1]$) at each rational endpoint $r_v \in \{-3\cdot\frac{9}{100}(1 - a)^2,\; 3 d_i + 3 d_i^2\}$ yields a degree-2 polynomial in $\lambda$ whose three $\lambda$-Bernstein control polynomials in $\mathbb{Q}[a]$ (dividing by $(1 - a)$ on `[993/1000, 1]`, min Bernstein `277/2500`) are certified strictly negative across all $(a, \lambda) \in [a_{\text{lo}}, a_{\text{hi}}] \times [0, 1]$, ruling out Case 2 for all $d \in [0, d_i(a)]$.
   - *Case 1 ($\frac{3}{10}(1 - a) \le u \le M_{2d}$):* Using $|\tilde{\Pi}| \le 1$, $\operatorname{Re}\tilde{J} \ge C_0 + (3 C_1 - 2 M_{2d} a^3)d - 3 C_2 u^2 \ge C_0 - 3 C_2 u^2 > 0$, monotone $[0, d_i(a)]$ envelopes on all error terms, and Bernstein-certified negativity of both $d$-power coefficients of the $u$-linear main slope (so its minimum on $[0, d_i(a)]$ occurs at $d = d_i(a)$), $(1 - |\tilde{J}|^2) - |\operatorname{Im}(\overline{\tilde{\Pi}}E_{2P} + \overline{C_{E1}}\tilde{J})| \le P_0(a) - P_1(a) u + P_2(a) u^2$ with $P_2(a) > 0$ Bernstein-certified convex in $u$, so checking $u \in \{\frac{3}{10}(1 - a),\, M_{2d}\}$ rules out Case 1 across all $d \in [0, d_i(a)]$.

All `12` pieces (`384` total Bernstein positivity checks) pass strictly in [verify_as10.py](verify_as10.py). Meanwhile, at $(a, \tilde{x}) = (\frac{99999}{100000}, \frac{999999}{1000000})$ (`99999/100000`, `999999/1000000`), both raw Two-Channel inequalities hold simultaneously at $c = \frac{3}{10}$ and $c = \frac{31}{100}$, confirming that no Two-Channel proof could ever reach this bound. $\blacksquare$

---

## 2. Goal 2 Proofs: Zero-Float $\mathbb{Q}[i]$ Adversarial Upper Bounds Across $n = 4..30$

### Theorem 3 (Adversarial $\mathbb{Q}[i]$ Upper Bounds Refuting $c_n \ge \frac{1}{3}$ and Miller's $c_n \ge \frac{3}{10}$ — PROVED & VERIFIED)
*For each degree $n \in \{4, 5, 6, 8, 11, 12, 15, 20, 25, 30\}$ (and an additional non-conjugate Gaussian-rational polynomial $p_{12,\mathbb{Q}[i]} \in \mathbb{Q}[i][z] \setminus \mathbb{Q}[z]$ at $n = 12$), [verify_as10.py](verify_as10.py) constructs $p(z) = \int_a^z n\prod_{r=1}^K (w - w_r)^{m_r}\,dw \in \mathbb{Q}[i][z]$ ($a \in (0, 1) \cap \mathbb{Q}$, $w_r \in \mathbb{Q}[i]$) and certifies in 100% zero-float primitive-$\mathbb{Z}[i]$ Marden–Schur–Cohn arithmetic that all $n$ zeros of $p$ lie strictly inside $|z| < 1$ and every critical point satisfies $|w_r - a| \ge R_{\text{lower}}$, proving the unconditional upper bounds in the table below ([receipt.json](receipt.json)):*

| Degree $n$ | Critical Family ($K$ pts) | Basepoint $a$ | Certified $R_{\text{lower}}$ | Exact Upper Bound $c_n \le c_n^{\text{upper}}$ | `c_upper_dec6` | $< \frac{1}{3}$? | $< \frac{3}{10}$? |
|---:|:---|---:|---:|---:|---:|:---:|:---:|
| $4$ | `3crit` (`3` pts) | `48761/50000` | `991383/1000000` | `3077500/8630697` | `0.356576` | No | No |
| **$5$** | `3crit-bdry` (`3` pts) | `9899/10000` | `49841/50000` | **`318000/999799`** | **`0.318063`** | **Yes** | No |
| $6$ | `3crit` (`3` pts) | `983/1250` | `1173/1250` | `96250/262461` | `0.366721` | No | No |
| $8$ | `5crit` (`5` pts) | `454/625` | `4659/5000` | `213125/621072` | `0.343156` | No | No |
| **$11$** | `3crit` (`3` pts) | `4231/5000` | `957721/1000000` | **`1056975/3253639`** | **`0.324859`** | **Yes** | No |
| **$12$** | `3crit` (`3` pts) | `4539/5000` | `972383/1000000` | **`690425/2092479`** | **`0.329955`** | **Yes** | No |
| $12$ ($\mathbb{Q}[i] \setminus \mathbb{Q}$) | `2crit-nonreal-qi` (`2` pts) | `789/800` | `198969/200000` | `16496/43395` | `0.380135` | No | No |
| **$15$** | `3crit` (`3` pts) | `449/500` | `4857/5000` | **`7150/22899`** | **`0.312240`** | **Yes** | No |
| **$20$** | `5crit` (`5` pts) | `4371/5000` | `4833/5000` | **`835000/2749359`** | **`0.303707`** | **Yes** | No |
| **$25$** | `4crit` (`4` pts) | `897/1000` | `486457/500000` | **`27086/92391`** | **`0.293167`** | **Yes** | **Yes** |
| **$30$** | `5crit` (`5` pts) | `913/1000` | `2443/2500` | **`7600/26477`** | **`0.287041`** | **Yes** | **Yes** |

*Consequences:*
1. **Unconditional Refutation of $c_n \ge \frac{1}{3}$ ($\forall n \ge 3$):** Certified across all `7` degrees `[5, 11, 12, 15, 20, 25, 30]`. In particular, at $n = 11$, our interior 3-critical-point configuration breaks Pod 9's $0.34508$ barrier down to $\frac{1056975}{3253639} \approx 0.324859 < \frac{1}{3}$.
2. **First Certified Zero-Float Disproof of Miller's 2004 Conjecture (`arXiv:math/0312130v2`, $c_n \ge \frac{3}{10}$) & Strict Separation Below Complex Quartics:** At $n = 25$ and $n = 30$, multi-cluster interior critical points push $c_{25} \le \frac{27086}{92391} < \frac{3}{10}$ and $c_{30} \le \frac{7600}{26477} < \frac{29}{100} < \frac{3}{10}$. Combining Theorem 2 and Theorem 3 yields the unconditional strict inequality
   $$\inf_{n \ge 2} c_n \le c_{30} \le \frac{7600}{26477} < \frac{3}{10} < \frac{31}{100} \le c_4.$$

*Proof.* For each witness, `build_qi_antideriv()` verifies $p(a) = 0$ and $p'(z) = n\prod_{r=1}^K (z - w_r)^{m_r}$ term-by-term over $\mathbb{Q}[i][z]$. Clearing denominators and dividing out integer content at each step (`zi_primitive_from_qi()`), `schur_cohn_open_unit_disk()` verifies all $n$ strict Marden–Schur–Cohn determinant inequalities $|a_m^{(m)}|^2 > |a_0^{(m)}|^2$ ($m = n, \dots, 1$), which by Marden's theorem is necessary and sufficient for all $n$ zeros of $p$ to lie in $|z| < 1 \subset \overline{\mathbb{D}}$ (note dividing by positive integer content preserves roots and strict norm inequalities identically). Finally, $d(p, a)^2 = \min_{1 \le r \le K} |w_r - a|^2 \ge R_{\text{lower}}^2$ is verified directly from the exact rational factorization of $p'(z)$ (and, whenever strict inequality $d(p, a)^2 > R_{\text{lower}}^2$ holds, also independently via $(n - 1)$-step reciprocal Schur–Cohn on $p'(a + R_{\text{lower}} w)$), giving $c_n \le \frac{1 - d(p, a)}{a(1 - a)} \le \frac{1 - R_{\text{lower}}}{a(1 - a)}$. $\blacksquare$

---

## 3. Goal 3 Proofs: All-$n$ Three-Channel Boundary Analysis, Borcea $2$-Variance Cap, & $\Theta(\frac{\ln n}{n})$ Windows

### Theorem 4 (Exact Three-Channel Boundary Laws, Universal Cohn `SC2` Limit, Center Windows & Borcea Cap — PROVED)
1. *(Part 4A — Universal Redundancy of the Gauss–Lucas Half-Plane Channel Behind Polar vs Universal All-$n$ Cohn `SC2` Escape):*
   - **(i) Gauss–Lucas Identity & Lower Bound:** For every $n \ge 2$, $p \in S(a)$ ($a \in (0, 1)$) with $d(p, a) \ge R > 0$, we have $\sum_{j=1}^{n-1}\frac{1}{a - w_j} = \frac{p''(a)}{p'(a)} = 2\sum_{k=1}^{n-1}\frac{1}{a - z_k}$, and since $|w_j| \le 1$ by Gauss–Lucas,
     $$\tilde{x} = \frac{1}{n - 1}\sum_{j=1}^{n-1}\operatorname{Re}(\tilde{q}_j) \ge \tilde{x}_{\text{GL}}(a, R) := \frac{R^2 + a^2 - 1}{2 a R}.$$
   - **(ii) Universal Strict Dominance of Polar Over $\tilde{x}_{\text{GL}}$ (Wall Confirmed):** For **every** integer $n \ge 2$, **every** $a \in (0, 1)$, and **every** $R > 0$ with $\tilde{x}_{\text{GL}}(a, R) \ge -1$,
     $$P_R\bigl(t,\, \tilde{x}_{\text{GL}}(a, R)\bigr) = 1 - (1 - a^2)(1 - t) - s_1^2 t(1 - t) < 1 \qquad \forall t \in [0, 1),$$
     so $\int_0^1 P_R(t, \tilde{x}_{\text{GL}})^{(n-1)/2}\,dt < 1$. By monotonicity of $P_R(t, \tilde{x})$ in $\tilde{x}$, **every $(a, \tilde{x})$ satisfying the Polar inequality automatically satisfies $\tilde{x} > \tilde{x}_{\text{GL}}(a, R)$ strictly**. Consequently, adjoining $\tilde{x} \ge \tilde{x}_{\text{GL}}(a, R)$ to Polar + Origin adds zero constraint anywhere on $(0, 1)$, and the exact 3-channel boundary threshold equals Pod 9's Two-Channel threshold identically:
     $$c_n^{\text{3ch-GL,bdry}} = c_n^{\text{2ch,bdry}} = \frac{(n - 2)(9 n^2 - 28 n + 27)}{6 n (n^3 - 4 n^2 + 6 n - 5)} < \frac{3}{2 n} \qquad \forall n \ge 4.$$
   - **(iii) Universal All-$n$ Single-Cluster Boundary Escape via Cohn `SC2` (Wall Broken to $\frac{1}{3}$):** On the single-cluster boundary polynomial $p(z) = (z - a + R)^n - R^n$ ($\tilde{q}_1 = \dots = \tilde{q}_{n-1} = 1$, where Origin collapses at $c = \frac{2n - 3}{n^2} = \Theta(1/n)$), Cohn's universal inequality $|e_{n-2}(z) - \overline{e_1(z)}\, e_{n-1}(z)| \le 1 - |e_{n-1}(z)|^2$ (Lemma 2.1(1)) has exact $a = 1 - \varepsilon \to 1^-$ expansion
     $$\bigl(1 - |e_{n-1}(z)|^2\bigr) - \bigl|e_{n-2}(z) - \overline{e_1(z)}\, e_{n-1}(z)\bigr| = (3 c - 1) n \varepsilon + \mathcal{O}(\varepsilon^2) \qquad \forall n \ge 4,\ \forall c \in \bigl(\tfrac{1}{n}, \tfrac{1}{2}\bigr),$$
     eliminating the single-cluster obstruction for **every $n \ge 4$** and **every $c < \frac{1}{3}$** (an $n$-independent universal threshold `1/3`, certified across $n \in \{4, 5, 6, 8, 10, 20, 50\}$ in [receipt.json](receipt.json)).
2. *(Part 4B — All-$n$ Doubled & $\Theta(\frac{\ln n}{n})$ Center Windows with $n$-Independent Constant $c = \frac{1}{2}$):*
   - **(i) Doubled All-Degree Window:** For **every integer $n \ge 2$** and **every $a \in \bigl[0, \frac{1}{n}\bigr]$**, $r_n(a) \le 1 - \frac{1}{2}a(1 - a)$ (doubling Pod 9's $\bigl[0, \frac{1}{2n}\bigr]$ across all degrees).
   - **(ii) Logarithmic All-Degree Window:** For **every integer $n \ge 6$**, setting $k_n := \lfloor \log_3(n / 2) \rfloor \ge 1$, every $a \in \bigl[0, \frac{k_n}{2 n}\bigr]$ satisfies $r_n(a) \le 1 - \frac{1}{2}a(1 - a)$ (width $\Theta(\frac{\ln n}{n}) \gg \frac{1}{2n}$, with $n$-independent quadratic constant $\frac{1}{2} \gg \frac{1}{n}$; e.g. `5x` wider than Pod 9 at $n = 486$ where $k_{486} = 5$ and $J_{485}(\frac{5}{972}; R) \approx 0.084656 < 1$).
3. *(Part 4C — Exact $\frac{1}{n}$ Boundary Cap of Borcea's $2$-Variance Bound):* For **every integer $n \ge 3$** and **every $a \in (0, 1)$**, the explicit monic polynomial $P_{n,a}(z) \in \mathbb{Q}[z]$ defined by
   $$P_{n,a}(z) := \begin{cases} (z - a)(z^2 - 1)^{\frac{n-3}{2}}(z^2 + a z + 1) & (n \text{ odd}), \\ (z - a)(z^2 - 1)^{\frac{n-4}{2}}(z + 1)\bigl(z^2 - (1 - a)z + 1\bigr) & (n \text{ even}), \end{cases}$$
   has $P_{n,a}(a) = 0$, all $n - 1$ remaining roots on $|z| = 1$, exact root centroid $\bar{z} = 0$, and exact root $2$-variance $\sigma_2(P_{n,a}) = \sqrt{1 - \frac{1 - a^2}{n}}$, so $\lim_{a \to 1^-} \frac{1 - \sigma_2(P_{n,a})}{a(1 - a)} = \frac{1}{n}$. Hence **Borcea's $2$-variance theorem (`arXiv:2610.12499`, `arXiv:2610.02035`) cannot prove $c_n > \frac{1}{n}$ for any $n \ge 3$**.

*Proof.* **Part 4A:** Writing $p(z) = (z - a)Q(z)$, $p'(a) = Q(a)$ and $p''(a) = 2 Q'(a)$ give $\sum_{j=1}^m \frac{1}{a - w_j} = \frac{p''(a)}{p'(a)} = 2\sum_{k=1}^m \frac{1}{a - z_k}$. Since $|w_j|^2 = a^2 - 2 a\operatorname{Re}(a - w_j) + |a - w_j|^2 \le 1$ and $1 - a^2 > 0$, $\operatorname{Re}\frac{1}{a - w_j} \ge \frac{1}{2a} - \frac{1 - a^2}{2 a |a - w_j|^2} \ge \frac{R^2 + a^2 - 1}{2 a R^2}$, giving (i) upon multiplying by $R$ and averaging. For (ii), observe $2 a \tilde{x}_{\text{GL}}(a, R) = \frac{R^2 - (1 - a^2)}{R} = R - s_1$; substituting into $P_R(t, \tilde{x}_{\text{GL}})$ gives
$$P_R(t, \tilde{x}_{\text{GL}}) = a^2 + (R - s_1)s_1 t + s_1^2 t^2 = a^2 + (1 - a^2)t - s_1^2 t(1 - t) = 1 - (1 - a^2)(1 - t) - s_1^2 t(1 - t) < 1$$
for all $t \in [0, 1)$, and $P_R(t, \tilde{x}_{\text{GL}}) \ge (a - s_1 t)^2 \ge 0$ when $\tilde{x}_{\text{GL}} \ge -1$, so $\int_0^1 P_R(t, \tilde{x}_{\text{GL}})^{m/2}\,dt < 1$. Explicit rational pairs $(a_n, \tilde{x}_n)$ at $c = c_n^{\text{2ch,bdry}} + \frac{1}{100 n^2}$ and $c = \frac{3}{2n}$ are also certified directly across $n \in \{4, 5, 6, 8, 10, 20, 50\}$ in [verify_as10.py](verify_as10.py). For (iii), let $\alpha := R - a = (1 - c)\varepsilon + c\varepsilon^2$. Dividing $p(z) = (z + \alpha)^n - R^n$ by $(z - a)$ gives $e_m = (-1)^{m+1}\frac{\alpha^n - R^n}{a}$, $e_{m-1} = \frac{(-1)^m(\alpha^n - R^n)/a - (-1)^{m-1} n\alpha^{n-1}}{a}$, and $e_1 = -a - n\alpha$. Since $\alpha = O(\varepsilon)$ and $n \ge 4$, $\alpha^{n-1} = O(\varepsilon^3)$ and $\alpha^n = O(\varepsilon^4)$, so $e_m = (-1)^m \frac{R^n}{a} + O(\varepsilon^4) = (-1)^m\bigl(1 + (1 - n c)\varepsilon\bigr) + O(\varepsilon^2)$ and $e_{m-1} = (-1)^m\frac{R^n}{a^2} + O(\varepsilon^3) = (-1)^m\bigl(1 + (2 - n c)\varepsilon\bigr) + O(\varepsilon^2)$, while $e_1 = -1 - \bigl(n(1 - c) - 1\bigr)\varepsilon + O(\varepsilon^2)$. Hence for $c \in (\frac{1}{n}, \frac{1}{2})$, $1 - |e_m|^2 = (2 n c - 2)\varepsilon + O(\varepsilon^2)$ and $|e_{m-1} - e_1 e_m| = |\bigl(2 - n c - 1 - n(1 - c) + 1 - 1 + n c\bigr)\varepsilon| + O(\varepsilon^2) = \bigl((n - 2) - n c\bigr)\varepsilon + O(\varepsilon^2)$, whose difference is $\bigl((2 n c - 2) - (n - 2 - n c)\bigr)\varepsilon = (3 c - 1) n \varepsilon + O(\varepsilon^2)$.

**Part 4B:** For $n = 2$, $r_2(a) = \frac{1 + a}{2} \le 1 - \frac{1}{2}a(1 - a)$ on $[0, 1]$. For $n \in \{3, 4\}$, `verify_goal3_all_n()` certifies $1 - J_{n-1}(a; 1 - \frac{1}{2}a(1 - a)) > 0$ on $[0, \frac{1}{n}]$ via exact Bernstein coefficients (`min = 1024/2187` at $n = 3$, `8032905/8388608` at $n = 4$). For $n \ge 5$ and $a \in (0, \frac{1}{n}]$, $R = 1 - \frac{1}{2}a(1 - a) > 1 - \frac{1}{2n} = \frac{2n - 1}{2n}$, so $a + \frac{1 - a^2}{R} = \frac{1 + a(R - a)}{R} < \frac{1 + 1/n}{(2n - 1)/(2n)} = \frac{2n + 2}{2n - 1} = 1 + \frac{3}{2n - 1}$, while $n\frac{1 - a^2}{R} > n(1 - \frac{1}{n^2}) = n - \frac{1}{n}$. At $n = 5$, $(\frac{12}{9})^5 = (\frac{4}{3})^5 = \frac{1024}{243} < \frac{24}{5}$ (`1024/243 < 24/5`). For $n \ge 6$, $\frac{3}{2n - 1} < \frac{5}{3 n}$ (since $9 n < 10 n - 5$), so $(1 + \frac{3}{2n - 1})^n < \sum_{j=0}^n \binom{n}{j}(\frac{5}{3 n})^j \le \sum_{j=0}^3 \frac{(5/3)^j}{j!} + \frac{(5/3)^4}{24}\sum_{r=0}^\infty (\frac{5}{15})^r = \frac{6881}{1296} < \frac{35}{6} = 6 - \frac{1}{6} \le n - \frac{1}{n}$ (`6881/1296 < 35/6`), giving $J_{n-1}(a; R) < 1$. For (ii), let $n \ge 6$ and $k_n = \lfloor \log_3(n / 2) \rfloor \ge 1$, so $3^{k_n} \le \frac{n}{2}$. Since $k_n \le 3^{k_n - 1} \le \frac{n}{6}$ for all $k_n \ge 1$ ($3^{k-1} \ge k \implies \frac{k_n}{2 n} \le \frac{3^{k_n}}{6 n} \le \frac{1}{12} < \frac{1}{6}$), $1 - a^2 > \frac{35}{36}$ and $\frac{1 + a}{1 - a/2} < 1 + 2a \le 1 + \frac{k_n}{n}$ (as $(1 - \frac{a}{2})(1 + 2a) = 1 + a + a(\frac{1}{2} - a) > 1 + a$). By Bernoulli's inequality, $(1 + \frac{k_n}{n}) \le (1 + \frac{1}{n})^{k_n}$, so $(1 + \frac{k_n}{n})^n \le [(1 + \frac{1}{n})^n]^{k_n} < 3^{k_n} \le \frac{n}{2} < \frac{35}{36} n < n\frac{1 - a^2}{R}$, proving $J_{n-1}(a; R) < \frac{18}{35} < 1$.

**Part 4C:** For $a \in (0, 1)$, both $z^2 + a z + 1$ (discriminant $a^2 - 4 < 0$) and $z^2 - (1 - a)z + 1$ (discriminant $(1 - a)^2 - 4 < 0$) have complex-conjugate roots of modulus $1$, while $z^2 - 1$ and $z + 1$ have roots in $\{\pm 1\}$. Summing all $n$ roots gives $a + 0 - a = 0$ ($n$ odd) and $a + 0 - 1 + (1 - a) = 0$ ($n$ even), so $\bar{z} = 0$ and $\sigma_2(P_{n,a})^2 = \frac{a^2 + (n - 1)}{n} = 1 - \frac{1 - a^2}{n}$. Thus $\frac{1 - \sigma_2(P_{n,a})}{a(1 - a)} = \frac{1 + a}{n a (1 + \sigma_2(P_{n,a}))} \to \frac{1}{n}$ as $a \to 1^-$. $\blacksquare$

---

## 4. Reproducibility Commands & Verification Summary

Every headline constant, polynomial identity, Bernstein check, and $\mathbb{Q}[i]$ Schur–Cohn reduction is reproduced from scratch in `< 4` s with zero floats:

```sh
# 1. Regenerate canonical receipt.json and print theorem summary:
TMPDIR=/Users/tyler/runroots.noindex/audacious-shadow/wave3/as10-sendov/tmp \
  OMP_NUM_THREADS=1 nice -n 15 \
  python3 -I docs/audacious/shadow/as10-sendov-beyond-two-channel/verify_as10.py \
  -o docs/audacious/shadow/as10-sendov-beyond-two-channel/receipt.json

# 2. Run all 17 pytest checks (79-col, zero-float/complex/Div AST on BOTH .py files,
#    single-letter CLI flags, Theorems 1-4, all 7 planted false variants, SHA-256):
TMPDIR=/Users/tyler/runroots.noindex/audacious-shadow/wave3/as10-sendov/tmp \
  OMP_NUM_THREADS=1 nice -n 15 \
  pytest --basetemp=/Users/tyler/runroots.noindex/audacious-shadow/wave3/as10-sendov/tmp/pytest_bt \
  -v docs/audacious/shadow/as10-sendov-beyond-two-channel/test_verify_as10.py
```

---

## Judgment Calls I Made / Assumptions You May Want to Override

1. **Certifying Compact $c_4 \ge \frac{31}{100}$ (`12` 1D Pieces, `< 1` s) Rather Than Pushing Toward $\frac{1}{3}$ via a Large 3D `SC3` Covering:** Numerical and asymptotic checks indicate the sharp complex quartic constant is $c_4 = \frac{1}{3}$ (matching real quartics in Miller's Theorem 5), with `Golden-Quartic` (`SC2`) already achieving boundary limit $\frac{1}{3}$ as $a \to 1^-$. Certifying $c_4 \ge \frac{31}{100} = 0.31$ in just `12` pure-rational 1D Bernstein pieces (`384` checks) already strictly beats **all three** relevant benchmarks — Borcea $2$-variance ($\frac{1}{4} = 0.25$), Pod 9's Two-Channel barrier ($\frac{59}{228} \approx 0.25877$), and Miller's 2004 constant ($\frac{3}{10} = 0.30$) — and strictly separates $c_4 \ge \frac{31}{100}$ above $c_{30} \le \frac{7600}{26477} \approx 0.287041$, without needing thousands of multivariate boxes. To push closer to $\frac{1}{3}$ around $a \approx 0.90$, adjoin the 3rd Schur–Cohn inequality `SC3` on `[43/50, 19/20]`.
2. **Primitive-$\mathbb{Z}[i]$ Open-Disk Antiderivative Certification (`|z_k| < 1`) for All Goal 2 Witnesses:** Scaling critical-point configurations inside $|z| \le 0.99985 < 1$ lets every witness across $n = 4..30$ pass strict $n$-step primitive-$\mathbb{Z}[i]$ Marden–Schur–Cohn in `0.36` s total without fragile boundary GCD splitting, sacrificing $< 3 \times 10^{-4}$ in $c_n$.
3. **Plain Reporting of the Scalar Gauss–Lucas Negative Result Alongside the Positive Cohn `SC2` Escape:** Rather than over-claiming that $\tilde{x} \ge \tilde{x}_{\text{GL}}(a, R)$ breaks Pod 9's $\Theta(1/n)$ wall, we proved the 4-line algebraic identity $P_R(t, \tilde{x}_{\text{GL}}) < 1$ showing Polar universally implies $\tilde{x} > \tilde{x}_{\text{GL}}$ everywhere on $(0, 1)$, and identified Cohn's second-moment step `SC2` as the exact higher-moment channel that lifts the single-cluster boundary limit to $\frac{1}{3}$ across all $n \ge 4$.


<!-- END SOURCE: Shadow Wall-Breaker AS10 Report (report.md) -->
