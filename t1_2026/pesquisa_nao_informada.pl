:- discontiguous inicial/2.
:- discontiguous final/2.
:- discontiguous parede/2.

% =============================================
% 1. ESTADOS INICIAIS E FINAIS
% =============================================

inicial(1, estado(pos(2,1), pos(2,2), [])).
final(1,   estado(_, pos(2,7), [])).

inicial(2, estado(pos(2,1), pos(2,2), [pos(2,4)])).
final(2,   estado(_, pos(2,7), [])).

inicial(3, estado(pos(2,1), pos(2,2), [pos(5,5)])).
final(3,   estado(_, pos(2,7), [])).

inicial(4, estado(pos(2,1), pos(2,2), [pos(2,4), pos(6,2)])).
final(4,   estado(_, pos(4,7), [])).

% =============================================
% TABULEIRO E PAREDES
% =============================================

limite(1, 7).

parede(1, pos(4,7)). parede(1, pos(1,6)). parede(1, pos(3,6)).
parede(1, pos(7,6)). parede(1, pos(4,4)). parede(1, pos(4,3)).
parede(1, pos(4,2)).

parede(2, pos(4,7)). parede(2, pos(1,6)). parede(2, pos(3,6)).
parede(2, pos(7,6)). parede(2, pos(4,4)). parede(2, pos(4,3)).
parede(2, pos(4,2)).

parede(3, pos(3,7)). parede(3, pos(1,6)). parede(3, pos(3,6)).
parede(3, pos(7,6)). parede(3, pos(4,4)). parede(3, pos(4,3)).
parede(3, pos(4,2)).

parede(4, pos(3,7)). parede(4, pos(1,6)). parede(4, pos(3,6)).
parede(4, pos(7,6)). parede(4, pos(4,4)). parede(4, pos(4,3)).
parede(4, pos(4,2)).

valida(Exemplo, pos(X,Y)) :-
    limite(Min, Max),
    X >= Min, X =< Max,
    Y >= Min, Y =< Max,
    \+ parede(Exemplo, pos(X,Y)).

% =============================================
% 2. OPERADORES DE TRANSIÇÃO
% =============================================

direccao( 0,  1).
direccao( 0, -1).
direccao(-1,  0).
direccao( 1,  0).

% Mover o Agente
transicao(Exemplo,
          estado(pos(AX,AY), Maq, Objs),
          estado(pos(NX,NY), Maq, Objs)) :-
    direccao(DX, DY),
    NX is AX + DX,
    NY is AY + DY,
    valida(Exemplo, pos(NX,NY)),
    \+ Maq = pos(NX,NY).

% Empurrar a máquina (apanha objeto automaticamente)
transicao(Exemplo,
          estado(pos(AX,AY), pos(MX,MY), Objs),
          estado(pos(MX,MY), pos(NMX,NMY), NovosObjs)) :-
    direccao(DX, DY),
    MX is AX + DX,
    MY is AY + DY,
    NMX is MX + DX,
    NMY is MY + DY,
    valida(Exemplo, pos(NMX,NMY)),
    ( member(pos(NMX,NMY), Objs) ->
        delete(Objs, pos(NMX,NMY), NovosObjs)
    ;
        NovosObjs = Objs
    ).

% =============================================
% 3. ALGORITMO BFS COM CONTADORES
% =============================================

% Ponto de entrada principal
% Devolve: Solucao, NVisitados, NMemoria
bfs(Exemplo, Solucao, NVisitados, NMemoria) :-
    inicial(Exemplo, Ini),
    bfs_aux(Exemplo, [[Ini]], [], 0, Solucao, NVisitados, NMemoria).

% Estado final encontrado
bfs_aux(Exemplo, [[Estado|Resto]|Fila], Visitados, Vis,
        Solucao, TotalVis, Mem) :-
    final(Exemplo, Estado), !,
    reverse([Estado|Resto], Solucao),
    TotalVis is Vis + 1,
    length(Fila, TamanhoFila),
    Mem is TamanhoFila + 1.

% Estado já visitado - ignorar
bfs_aux(Exemplo, [[Estado|_]|Fila], Visitados, Vis,
        Solucao, TotalVis, Mem) :-
    member(Estado, Visitados), !,
    bfs_aux(Exemplo, Fila, Visitados, Vis, Solucao, TotalVis, Mem).

% Expandir estado
bfs_aux(Exemplo, [[Estado|Resto]|Fila], Visitados, Vis,
        Solucao, TotalVis, Mem) :-
    findall([Novo,Estado|Resto],
            (transicao(Exemplo, Estado, Novo),
             \+ member(Novo, Visitados),
             \+ member(Novo, [Estado|Resto])),
            Filhos),
    append(Fila, Filhos, NovaFila),
    Vis1 is Vis + 1,
    bfs_aux(Exemplo, NovaFila, [Estado|Visitados], Vis1, Solucao, TotalVis, Mem).

% =============================================
% QUERY PARA TESTAR
% =============================================
% ?- bfs(1, Solucao, Visitados, Memoria).
% ?- bfs(2, Solucao, Visitados, Memoria).
% ?- bfs(3, Solucao, Visitados, Memoria).
% ?- bfs(4, Solucao, Visitados, Memoria).