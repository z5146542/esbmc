add_executable(c2gil c2gil.cpp c_language.cpp clang_options.cpp)

target_include_directories(c2gil
    PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}
    PRIVATE ${CLANG_INCLUDE_DIRS}
    PRIVATE ${CMAKE_CURRENT_BINARY_DIR}
)

target_link_libraries(c2gil PRIVATE
    goto2gil langapi clangcfrontend_stuff clibs clangcfrontend filesystem
    ESBMC::boost ${OS_INCLUDE_LIBS})
